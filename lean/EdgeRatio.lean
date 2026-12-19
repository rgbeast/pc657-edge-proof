module
public import EdgeSlots
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

-- Only the color at the changed end may need repair.
theorem repair_end (e : AtEdge v y p q) (σ : Coloring L) (hs : σ ∈ configurations p) :
    ∃ τ ∈ configurations q, ∀ i : L, i ≠ v → τ i = σ i := by
  let f := fun x => if h : x ∈ L then σ ⟨x,h⟩
    else if h : x ∈ exterior L then q v ⟨x,h⟩ else 0
  obtain ⟨c,hc⟩ := Strip.spare v.val f
  let τ := fun i : L => if i = v then c else σ i
  have ok : valid p σ := (mem_filter.mp hs).2
  have avoid (i : L) (hi : latticeDistance v.val i.val = 1) : c ≠ σ i := by
    simpa [f,i.property] using hc i.val hi
  refine ⟨τ,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,fun i hi => ite_eq_right hi⟩
  · intro i j adj
    unfold τ
    split <;> split
    · subst i; subst j; simp [latticeDistance] at adj
    · subst i; exact avoid _ adj
    · subst j; exact (avoid _ (Strip.rev adj)).symm
    exact ok.1 _ _ adj
  intro i z adj
  by_cases hi : i = v
  · subst i
    simpa [τ,f,z.property.1,z.property] using hc z.val adj
  have eq : p i z = q i z := by
    by_contra no
    exact hi (Subtype.ext (e.2 i z adj no).1)
  rw [← eq,show τ i = σ i from ite_eq_right hi]
  exact ok.2 _ _ adj

theorem ratio_edge (e : AtEdge v y p q) :
    (configurations p).card ≤ 2 * (configurations q).card := by
  let D := configurations p \ configurations q
  have fixed (σ) (h : σ ∈ D) : σ v = q v y := by
    by_contra ne
    exact (mem_sdiff.mp h).2 (transfer e.flip σ (mem_sdiff.mp h).1 ne)
  choose τ ht same using fun σ : ↥D => repair_end e σ.val (mem_sdiff.mp σ.property).1
  have le : D.card ≤ (configurations q).card := by
    let g : ↥D → ↥(configurations q) := fun σ => ⟨τ σ,ht σ⟩
    have inj : Function.Injective g := by
      intro a b eq
      apply Subtype.ext
      funext i
      by_cases hi : i = v
      · subst i; rw [fixed _ a.property,fixed _ b.property]
      rw [← same a i hi,← same b i hi]
      exact congrFun (congrArg Subtype.val eq : τ a = τ b) i
    simpa using Fintype.card_le_of_injective g inj
  have bd : (configurations p ∩ configurations q).card ≤ (configurations q).card :=
    card_le_card inter_subset_right
  have t := card_sdiff_add_card_inter (configurations p) (configurations q)
  change D.card + _ = _ at t
  omega

theorem ratio_chain {M : Finset Vertex} (P : ℕ → Pins M) (n : ℕ)
    (step : ∀ i < n, (configurations (P i)).card ≤ 2 * (configurations (P (i+1))).card) :
    (configurations (P 0)).card ≤ 2^n * (configurations (P n)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih (fun i hi => step i (by omega))).trans ?_
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (step n (by omega))

-- Keep the length and the chosen sites, which Route packages existentially.
namespace Schedule
variable (s : Schedule v) (p : Pins L) (c b : Fin 5)
theorem step_data :
    s.state p c b 0 = after p v c ∧
    (∀ i j, latticeDistance i.val j.val = 1 → s.state p c b s.n i j = after p v b i j) ∧
    ∀ i < s.n, s.site i ∈ L.erase v.val ∧ latticeDistance (s.site i) v.val = 1 ∧
      One (s.site i) (s.state p c b i) (s.state p c b (i+1)) := by
  refine ⟨?_,?_,?_⟩
  · funext i
    simp [state]
  · intro i z e
    unfold state
    split
    · rfl
    · rename_i hn
      have ne : z.val ≠ v.val := fun eq =>
        hn (s.covers _ i.property (by rw [eq] at e; exact e))
      simp [after,ne]
  intro j hj
  obtain ⟨hm,he⟩ := s.hit j hj
  refine ⟨hm,he,⟨v.val,notMem_erase _ _,s.site j,hm,he⟩,he,?_⟩
  intro i z _ ne
  constructor
  · by_contra no
    have eq : (∃ a < j+1, s.site a = i.val) ↔ ∃ a < j, s.site a = i.val := by
      constructor
      · rintro ⟨a,ha,h⟩
        have na : a ≠ j := by rintro rfl; exact no h.symm
        exact ⟨a,by omega,h⟩
      · rintro ⟨a,ha,h⟩
        exact ⟨a,by omega,h⟩
    apply ne
    simp only [state,eq]
  · apply Subtype.ext
    change z.val = v.val
    by_contra no
    apply ne
    unfold state
    split <;> split <;> simp [after,no]
end Schedule

theorem after_ratio (p : Pins L) (v : L) (a b : Fin 5) :
    (configurations (after p v a)).card ≤
      2^(children v).card * (configurations (after p v b)).card := by
  let s := canonical v
  obtain ⟨start,stop,steps⟩ := s.step_data p a b
  have done : configurations (s.state p a b s.n) = configurations (after p v b) := by
    ext σ
    simp only [configurations,mem_filter,mem_univ,true_and,valid]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hij => by rw [stop i j hij]
  have size : s.n = (children v).card := Fintype.card_coe _
  rw [← done,← start,← size]
  apply ratio_chain
  intro i hi
  obtain ⟨hm,_,z,hz⟩ := steps i hi
  exact ratio_edge (v := ⟨_,hm⟩) (y := z) hz

theorem mass_ratio (p : Pins L) (v : L) (a b : Fin 5) (hb : allowed p v b) :
    rootMass p v a ≤ 2^(children v).card * rootMass p v b := by
  have fid (i) (hi : allowed p v i) :
      ((configurations p).filter fun σ => σ v = i).card =
        (configurations (after p v i)).card := by
    simpa using delete_count p v i hi (fun _ => True)
  by_cases ha : allowed p v a
  · rw [rootMass,rootMass,fid a ha,fid b hb,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast after_ratio p v a b
  have empty : ((configurations p).filter fun σ => σ v = a) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro σ hs he
    apply ha
    rw [← he]
    exact (show valid p σ from (mem_filter.mp hs).2).2 v
  rw [rootMass,empty,card_empty,Nat.cast_zero,zero_div,rootMass]
  positivity

end
end PC000657.Edge
#print axioms PC000657.Edge.mass_ratio
