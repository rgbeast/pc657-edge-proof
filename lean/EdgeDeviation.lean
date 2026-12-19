module
public import EdgeThreeMass
@[expose] public section
namespace PC000657.Edge.Fiber
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

abbrev KidAt (v : L) := ↥(children v)
def touches (v : L) (a : Fin 5) (σ : RestMap v) :=
  univ.filter fun i : KidAt v => σ (child i) = a

def deviation (p : Pins L) (v : L) (a : Fin 5) (i : KidAt v) :=
  (base p v).filter fun σ => touches v a σ = {i}

theorem no_touch (p : Pins L) (v : L) (a : Fin 5) :
    configurations (after p v a) = (base p v).filter fun σ => touches v a σ = ∅ := by
  rw [reban p v (fun _ => a) (after p v a) (fun _ _ => rfl)]
  ext σ
  rw [mem_filter,mem_filter]
  simp only [touches,filter_eq_empty_iff,mem_univ,forall_const,avoids]
  rfl

theorem deviation_sum (p : Pins L) (v : L) (a : Fin 5) :
    (configurations (after p v a)).card + (∑ i, (deviation p v a i).card) ≤
      (base p v).card := by
  let S := univ.image (fun i : KidAt v => ({i} : Finset (KidAt v)))
  have ne : ∅ ∉ S := by simp [S]
  have le := card_le_card (filter_subset (fun σ => touches v a σ ∈ insert ∅ S) (base p v))
  rw [← sum_card_fiberwise_eq_card_filter, sum_insert ne] at le
  have inj : Set.InjOn (fun i : KidAt v => ({i} : Finset (KidAt v))) ↑(univ : Finset (KidAt v)) :=
    fun i _ j _ h => singleton_inj.mp h
  unfold S at le
  rw [sum_image inj] at le
  rw [no_touch]
  exact le

def patch (p : Pins L) (v : L) (a b : Fin 5) (i : KidAt v) : Pins (L.erase v.val) :=
  fun j => after p v (if j.val = i.val then b else a) j

def rootSlot (i : KidAt v) : exterior (L.erase v.val) :=
  ⟨v.val,notMem_erase _ _,i.val,(child i).property,child_level i⟩

theorem patch_edge (p : Pins L) (v : L) (a b : Fin 5) (i : KidAt v) :
    AtEdge (child i) (rootSlot i) (after p v a) (patch p v a b i) := by
  refine ⟨child_level i,?_⟩
  intro j z _ ne
  constructor
  · by_contra h
    apply ne
    simp [patch] at h ⊢
    rw [ite_eq_right h]
  apply Subtype.ext
  change z.val = v.val
  by_contra no
  apply ne
  simp [patch,after,no]

theorem patch_count (p : Pins L) (v : L) (a b : Fin 5) (ne : a ≠ b) (i : KidAt v)
    (ok : pinOK p v (child i) a) :
    (configurations (after (after p v a) (child i) a)).card = (deviation p v a i).card := by
  have allow : allowed (patch p v a b i) (child i) a := by
    intro z adj
    by_cases h : z.val = v.val
    · simpa [patch,after,h,child] using ne
    simpa [patch,after,h] using ok z adj h
  rw [after_config (patch_edge p v a b i) a]
  have e := delete_count _ _ _ allow (fun _ => True)
  simp only [filter_true] at e
  rw [← e,reban p v (fun x => if x = i.val then b else a) (patch p v a b i) (fun _ _ => rfl)]
  apply congrArg card
  ext σ
  rw [mem_filter,mem_filter,deviation,mem_filter]
  change (_ ∧ ∀ j : KidAt v, σ (child j) ≠ (if j.val = i.val then b else a)) ∧
    σ (child i) = a ↔ _
  constructor
  · rintro ⟨⟨hs,h⟩,hi⟩
    refine ⟨hs,?_⟩
    ext j
    simp only [touches,mem_filter,mem_univ,true_and,mem_singleton]
    by_cases eq : j = i
    · subst j; exact iff_of_true hi rfl
    exact iff_of_false (by simpa [show j.val ≠ i.val from fun e => eq (Subtype.ext e)] using h j) eq
  rintro ⟨hs,h⟩
  have eq (j : KidAt v) : σ (child j) = a ↔ j = i := by
    have mm : j ∈ touches v a σ ↔ j ∈ ({i} : Finset (KidAt v)) := by rw [h]
    simpa [touches] using mm
  refine ⟨⟨hs,fun j => ?_⟩,(eq i).mpr rfl⟩
  split
  next hji => rw [(eq j).mpr (Subtype.ext hji)]; exact ne
  next hji => exact fun ha => hji (congrArg Subtype.val ((eq j).mp ha))

def deg (i : KidAt v) := degree (L.erase v.val) i.val

theorem blocked_other (p : Pins L) (v : L) (a : Fin 5) (i : KidAt v)
    (ok : pinOK p v (child i) a) (le : deg i ≤ 2) :
    ∃ b : Fin 5, b ≠ a ∧ ¬ allowed (after p v a) (child i) b := by
  have t := slot_count (child i) (rootSlot i) (child_level i)
  change (slots (child i) v.val).card + deg i = 3 at t
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (slots (child i) v.val).card by omega)
  obtain ⟨ne,hn⟩ := mem_erase.mp hz
  obtain ⟨nbr,out⟩ := mem_sdiff.mp hn
  have adj := neighbor_step nbr
  let r : exterior (L.erase v.val) := ⟨z,out,i.val,(child i).property,adj⟩
  have nr : r.val ≠ v.val := ne
  refine ⟨after p v a (child i) r,?_,fun h => h r adj rfl⟩
  simpa [after,nr] using (ok r adj nr).symm

theorem deviation_bound (p : Pins L) (v : L) (a : Fin 5) (i : KidAt v)
    (ok : pinOK p v (child i) a) (le : deg i ≤ 2) :
    (configurations (after p v a)).card ≤ 3 * (2 ^ deg i * (deviation p v a i).card) := by
  obtain ⟨b,ne,hb⟩ := blocked_other p v a i ok le
  let q := after p v a
  let S := (univ.erase a).erase b
  have sz : S.card = 3 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩)]
    simp
  have mem (σ) (h : σ ∈ configurations q) : σ (child i) ∈ S := by
    have allow : allowed q (child i) (σ (child i)) := (show valid q σ from (mem_filter.mp h).2).2 _
    have ha := allow (rootSlot i) (child_level i)
    have diff : σ (child i) ≠ a := by simpa [q,after,rootSlot] using ha
    exact mem_erase.mpr ⟨fun eq => hb (eq ▸ allow),mem_erase.mpr ⟨diff,mem_univ _⟩⟩
  have bound (c : Fin 5) : ((configurations q).filter fun σ => σ (child i) = c).card ≤
      2 ^ deg i * (deviation p v a i).card := by
    by_cases hc : allowed q (child i) c
    · have eq := delete_count q (child i) c hc (fun _ => True)
      simp only [filter_true] at eq
      rw [eq,← patch_count p v a b ne.symm i ok]
      exact after_ratio q (child i) c a
    have empty : ((configurations q).filter fun σ => σ (child i) = c) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro σ hs e
      apply hc
      rw [← e]
      exact (show valid q σ from (mem_filter.mp hs).2).2 _
    rw [empty,card_empty]
    omega
  have total := sum_le_sum (s := S) fun c _ => bound c
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem mem,sum_const,sz,smul_eq_mul] at total
  exact total

end
end PC000657.Edge.Fiber
#print axioms PC000657.Edge.Fiber.deviation_bound
#print axioms PC000657.Edge.Fiber.deviation_sum
