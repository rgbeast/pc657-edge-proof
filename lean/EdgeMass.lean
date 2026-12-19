module
public import EdgeDelete
@[expose] public section
namespace PC000657.Edge
open Finset
noncomputable section
variable {L U : Finset Vertex}

theorem feasible (p : Pins L) : (configurations p).Nonempty := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with h|⟨x,hx⟩
    · subst L
      refine ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
      · intro i; exact False.elim (notMem_empty _ i.property)
      · intro i; exact False.elim (notMem_empty _ i.property)
    let v : L := ⟨x,hx⟩
    obtain ⟨c,hc⟩ := Strip.spare x (fun y => if h : y ∈ exterior L then p v ⟨y,h⟩ else 0)
    have allow : allowed p v c := by
      intro y e
      simpa [y.property] using hc y.val e
    obtain ⟨r,hr⟩ := ih _ (erase_ssubset hx) (after p v c)
    exact ⟨grow v c r,mem_filter.mpr ⟨mem_univ _,restore p v c allow r (mem_filter.mp hr).2⟩⟩

theorem root_total (p : Pins L) (v : L) : ∑ c, rootMass p v c = 1 := by
  simp only [rootMass,← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  exact div_self (Nat.cast_ne_zero.mpr (card_pos.mpr (feasible p)).ne')

def AtEdge (v : L) (y : exterior L) (p q : Pins L) : Prop :=
  latticeDistance v.val y.val = 1 ∧
  ∀ (x : L) (z : exterior L), latticeDistance x.val z.val = 1 →
    p x z ≠ q x z → x.val = v.val ∧ z = y

theorem AtEdge.flip {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q) :
    AtEdge v y q p := ⟨e.1,fun i j h ne => e.2 i j h ne.symm⟩

theorem transfer {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (σ : Coloring L) (hs : σ ∈ configurations q) (ok : σ v ≠ p v y) :
    σ ∈ configurations p := by
  classical
  have h : valid q σ := (mem_filter.mp hs).2
  refine mem_filter.mpr ⟨mem_univ _,h.1,?_⟩
  intro i j hij
  by_cases same : p i j = q i j
  · rw [same]; exact h.2 _ _ hij
  obtain ⟨hi,hj⟩ := e.2 i j hij same
  rwa [show i = v from Subtype.ext hi,hj]

def delta (p q : Pins L) (v : L) (c : Fin 5) := rootMass p v c - rootMass q v c

theorem positive {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card)
    (c : Fin 5) (ne : c ≠ p v y) : 0 ≤ delta p q v c := by
  apply sub_nonneg.mpr
  unfold rootMass
  refine div_le_div₀ (Nat.cast_nonneg _) ?_ (by exact_mod_cast card_pos.mpr (feasible p))
    (by exact_mod_cast order)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ h
  obtain ⟨hs,hc⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨transfer e σ hs (hc.symm ▸ ne),hc⟩

def loss (p q : Pins L) : ℝ := by
  classical
  exact 1 - ((configurations p ∩ configurations q).card : ℝ) /
    max ((configurations p).card : ℝ) ((configurations q).card : ℝ)

theorem loss_symm (p q : Pins L) : loss p q = loss q p := by
  unfold loss
  rw [inter_comm,max_comm]

theorem lost_mass {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card) :
    ∑ c ∈ univ.erase (p v y), delta p q v c = loss p q := by
  classical
  have no (σ : Coloring L) (h : σ ∈ configurations p) : σ v ≠ p v y :=
    (show valid p σ from (mem_filter.mp h).2).2 v y e.1
  have zero : rootMass p v (p v y) = 0 := by
    have empty : ((configurations p).filter fun σ => σ v = p v y) = ∅ :=
      filter_eq_empty_iff.mpr no
    simp [rootMass,empty]
  have total : ∑ c, delta p q v c = 0 := by
    simp only [delta,sum_sub_distrib,root_total,sub_self]
  rw [← sum_erase_add _ _ (mem_univ (p v y)),show delta p q v (p v y) = 0 - rootMass q v (p v y) by unfold delta; rw [zero]] at total
  have eq : (configurations q).filter (fun σ => ¬ σ v = p v y) =
      configurations p ∩ configurations q := by
    ext σ
    rw [mem_filter,mem_inter]
    exact ⟨fun h => ⟨transfer e σ h.1 h.2,h.1⟩, fun h => ⟨h.2,no _ h.1⟩⟩
  have card := card_filter_add_card_filter_not (s := configurations q)
    (fun σ => σ v = p v y)
  rw [eq] at card
  have pos : (0:ℝ) < (configurations q).card := by exact_mod_cast card_pos.mpr (feasible q)
  have frac : rootMass q v (p v y) = loss p q := by
    unfold loss rootMass
    rw [max_eq_right (by exact_mod_cast order),eq_sub_iff_add_eq,← add_div,
      ← Nat.cast_add,card,div_self pos.ne']
  rw [← frac]
  linarith only [total]

/-- Exact centered expansion of the original joint marginals. -/
theorem centered_law (p q : Pins L) (v : L) (hp : One v.val p q)
    (h : U ⊆ L.erase v.val) (b : Fin 5) (η : Coloring U) :
    law (h.trans (erase_subset v.val L)) p η - law (h.trans (erase_subset v.val L)) q η =
    ∑ c ∈ univ.erase b, delta p q v c *
      (law h (after p v c) η - law h (after p v b) η) := by
  let F := fun c => law h (after p v c) η
  have total : ∑ c, delta p q v c = 0 := by
    simp only [delta,sum_sub_distrib,root_total,sub_self]
  rw [disintegrate p v h,disintegrate q v h]
  simp only [← after_eq p q v hp h]
  change _ = ∑ c ∈ univ.erase b, delta p q v c * (F c - F b)
  have eq : (∑ c ∈ univ.erase b, delta p q v c * (F c - F b)) =
      ∑ c, delta p q v c * (F c - F b) := by
    rw [← sum_erase_add _ _ (mem_univ b)]
    simp
  rw [eq]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,total,zero_mul,sub_zero]
  simp only [delta,sub_mul,sum_sub_distrib,F]


theorem ordered_bound {v : L} {y : exterior L} {p q : Pins L} (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card)
    (h : U ⊆ L.erase v.val) :
    dist (law (h.trans (erase_subset v.val L)) p) (law (h.trans (erase_subset v.val L)) q) ≤
      ∑ c ∈ univ.erase (p v y), delta p q v c *
        dist (law h (after p v c)) (law h (after p v (p v y))) := by
  let b := p v y
  let F := fun c => law h (after p v c)
  have pt (η : Coloring U) :
      |law (h.trans (erase_subset v.val L)) p η - law (h.trans (erase_subset v.val L)) q η| ≤
        ∑ c ∈ univ.erase b, delta p q v c * |F c η - F b η| := by
    rw [centered_law p q v ⟨y,e⟩ h b]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro c hc
    rw [abs_mul,abs_of_nonneg (positive e order c (mem_erase.mp hc).1)]
  unfold dist
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun η _ => pt η)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [sum_comm]
  simp only [← mul_sum,mul_left_comm _ (1/2 : ℝ),F,b]
  exact le_rfl

def degree (L : Finset Vertex) (x : Vertex) :=
  ((L.erase x).filter (fun z => latticeDistance z x = 1)).card

theorem child_bound (v : L) (p q : Pins L) (e : One v.val p q)
    (h : U ⊆ L.erase v.val) (K : ℝ)
    (bound : ∀ x ∈ L.erase v.val, latticeDistance x v.val = 1 →
      ∀ a b : Pins (L.erase v.val), One x a b → dist (law h a) (law h b) ≤ K) :
    dist (law (h.trans (erase_subset v.val L)) p) (law (h.trans (erase_subset v.val L)) q) ≤
      loss p q * degree L v.val * K := by
  obtain ⟨y,ey⟩ := e
  have aux (a b : Pins L) (ee : AtEdge v y a b)
      (ord : (configurations a).card ≤ (configurations b).card) :
      dist (law (h.trans (erase_subset v.val L)) a) (law (h.trans (erase_subset v.val L)) b) ≤
        loss a b * degree L v.val * K := by
    refine (ordered_bound ee ord h).trans ?_
    rw [← lost_mass ee ord,mul_assoc,sum_mul]
    refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
      (switchBound a v h c (a v y) K bound) (positive ee ord c (mem_erase.mp hc).1)
  rcases le_total (configurations p).card (configurations q).card with ord|ord
  · exact aux p q ey ord
  rw [loss_symm]
  have sym (a b : Coloring U → ℝ) : dist a b = dist b a := by
    unfold dist
    exact congrArg _ (sum_congr rfl fun _ _ => abs_sub_comm ..)
  rw [sym]
  exact aux q p (AtEdge.flip ey) ord

end
end PC000657.Edge
#print axioms PC000657.Edge.feasible
#print axioms PC000657.Edge.lost_mass
#print axioms PC000657.Edge.ordered_bound
#print axioms PC000657.Edge.child_bound
