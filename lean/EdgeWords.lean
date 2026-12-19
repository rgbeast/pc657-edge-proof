module
public import EdgeBridge
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def base (p : Pins L) (v : L) : Finset (Coloring (L.erase v.val)) :=
  univ.filter fun r =>
    (∀ i j, latticeDistance i.val j.val = 1 → r i ≠ r j) ∧
    (∀ (i : L.erase v.val) (z : exterior (L.erase v.val)),
      latticeDistance i.val z.val = 1 → z.val ≠ v.val → r i ≠ after p v 0 i z)

abbrev childSub (v : L) : children v ⊆ L.erase v.val := filter_subset _ _

def wordCount (p : Pins L) (v : L) (x : Coloring (children v)) : ℕ :=
  ((base p v).filter fun r => proj (childSub v) r = x).card

def avoids (v : L) (b : Vertex → Fin 5) (x : Coloring (children v)) : Prop :=
  ∀ i, x i ≠ b i.val

/-- A comparison with arbitrary bans on the edges of the deleted root
is a filter of one fixed residual sample space. -/
theorem reban (p : Pins L) (v : L) (b : Vertex → Fin 5) (a : Pins (L.erase v.val))
    (agree : ∀ i z, a i z = after p v (b i.val) i z) :
    configurations a = (base p v).filter fun r => avoids v b (proj (childSub v) r) := by
  ext r
  simp only [configurations,base,mem_filter,mem_univ,true_and,valid]
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨⟨hi,?_⟩,?_⟩
    · intro i z adj ne
      have h := he i z adj
      rw [agree] at h
      simpa [after,ne] using h
    · intro i
      obtain ⟨hm,adj⟩ := mem_filter.mp i.property
      let z : exterior (L.erase v.val) := ⟨v.val,notMem_erase _ _,i.val,hm,adj⟩
      have h := he ⟨_,hm⟩ z adj
      rw [agree] at h
      simpa [after,z,proj,restrict₂] using h
  · rintro ⟨⟨hi,he⟩,ha⟩
    refine ⟨hi,?_⟩
    intro i z adj
    rw [agree]
    by_cases eq : z.val = v.val
    · have ad : latticeDistance i.val v.val = 1 := by rw [eq] at adj; exact adj
      have h := ha ⟨_,mem_filter.mpr ⟨i.property,ad⟩⟩
      simpa [after,eq,proj,restrict₂] using h
    · simpa [after,eq] using he i z adj eq

theorem read_words (p : Pins L) (v : L) (F : Coloring (children v) → Prop) [DecidablePred F] :
    ((base p v).filter fun r => F (proj (childSub v) r)).card =
      ∑ x, if F x then wordCount p v x else 0 := by
  let S := (base p v).filter fun r => F (proj (childSub v) r)
  have eq : ∑ x, (S.filter fun r => proj (childSub v) r = x).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  refine eq.symm.trans (sum_congr rfl ?_)
  intro x _
  by_cases hx : F x
  · rw [ite_eq_left hx]
    unfold wordCount S
    congr 1
    ext r
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by rw [h.2]; exact hx⟩,h.2⟩⟩
  · rw [ite_eq_right hx,card_eq_zero,filter_eq_empty_iff]
    intro r hr e
    exact hx (e ▸ (mem_filter.mp hr).2)


def Schedule.ban (s : Schedule v) (c b : Fin 5) (j : ℕ) (x : Vertex) :=
  if ∃ i < j, s.site i = x then b else c

theorem schedule_filter (s : Schedule v) (p : Pins L) (c b : Fin 5) (j : ℕ) :
    configurations (s.state p c b j) =
      (base p v).filter fun r => avoids v (s.ban c b j) (proj (childSub v) r) := by
  apply reban
  intro i z
  unfold Schedule.state Schedule.ban
  split <;> rfl

theorem switched_count (s : Schedule v) (p : Pins L) (c b : Fin 5) (j : ℕ) :
    (configurations (s.state p c b j)).card =
      ∑ x, if avoids v (s.ban c b j) x then wordCount p v x else 0 := by
  rw [schedule_filter]
  exact read_words p v (avoids v (s.ban c b j))

theorem overlap_count (s : Schedule v) (p : Pins L) (c b : Fin 5) (j k : ℕ) :
    (configurations (s.state p c b j) ∩ configurations (s.state p c b k)).card =
      ∑ x, if avoids v (s.ban c b j) x ∧ avoids v (s.ban c b k) x
        then wordCount p v x else 0 := by
  rw [schedule_filter,schedule_filter,← read_words p v (fun x =>
    avoids v (s.ban c b j) x ∧ avoids v (s.ban c b k) x)]
  congr 1
  ext r
  simp only [mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem after_config (e : AtEdge v y p q) (c : Fin 5) :
    configurations (after p v c) = configurations (after q v c) := by
  have eq (i : L.erase v.val) (z : exterior (L.erase v.val))
      (adj : latticeDistance i.val z.val = 1) : after p v c i z = after q v c i z := by
    unfold after
    split
    · rfl
    · by_contra ne
      exact (mem_erase.mp i.property).1 (e.2 _ _ adj ne).1
  ext r
  simp only [configurations,mem_filter,mem_univ,true_and,valid]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun z =>
    forall_congr' fun adj => by rw [eq i z adj]

theorem released_count (e : AtEdge v y p q) (c : Fin 5)
    (hc : allowed p v c ∨ allowed q v c) :
    ((released p q).filter (fun σ => σ v = c)).card =
      ∑ x, if avoids v (fun _ => c) x then wordCount p v x else 0 := by
  have aux (a d : Pins L) (ad : AtEdge v y a d) (ok : allowed a v c) :
      ((released a d).filter (fun σ => σ v = c)).card = (configurations (after a v c)).card := by
    have eq : (released a d).filter (fun σ => σ v = c) =
        (configurations a).filter (fun σ => σ v = c) := by
      ext σ
      rw [mem_filter,mem_filter,released,mem_union]
      refine ⟨?_,fun h => ⟨Or.inl h.1,h.2⟩⟩
      rintro ⟨ha|hd,eq⟩
      · exact ⟨ha,eq⟩
      exact ⟨transfer ad σ hd (by rw [eq]; exact ok y ad.1),eq⟩
    rw [eq]
    simpa only [filter_true] using delete_count a v c ok (fun _ => True)
  have card : ((released p q).filter (fun σ => σ v = c)).card =
      (configurations (after p v c)).card := by
    rcases hc with h|h
    · exact aux p q e h
    rw [after_config e,show released p q = released q p from union_comm _ _]
    exact aux q p e.flip h
  rw [card,reban p v (fun _ => c) (after p v c) (fun _ _ => rfl)]
  exact read_words p v (avoids v (fun _ => c))

end
end PC000657.Edge
#print axioms PC000657.Edge.switched_count
#print axioms PC000657.Edge.overlap_count
#print axioms PC000657.Edge.released_count
