module
public import EdgeInfluence
@[expose] public section
namespace PC000657.Edge.Intrinsic
open Finset Strip
noncomputable section
variable {L U : Finset Vertex}

theorem away_of_lattice {v : Vertex} {k : ℕ}
    (far : ∀ x ∈ U, k ≤ latticeDistance v x) : Away L U k v := by
  induction k generalizing v with
  | zero => trivial
  | succ k ih =>
    rw [Away]
    constructor
    · intro hv
      have := far v hv
      simp [latticeDistance] at this
    intro w _ hw
    apply ih
    intro x hx
    have := far x hx
    unfold latticeDistance at *
    omega

def contacts (y : exterior L) := L.attach.filter fun i => latticeDistance i.val y.val = 1

theorem at_most_four (y : exterior L) : (contacts y).card ≤ 4 := by
  have sub : (contacts y).image Subtype.val ⊆ neighbors y.val := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact nearby (rev (mem_filter.mp hi).2)
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card sub).trans ?_
  unfold neighbors
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))

theorem one (counts : CountBound) (h : U ⊆ L) (s t : Coloring (exterior L)) (y : exterior L)
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (agree : ∀ z, z ≠ y → s z = t z) (n : ℕ)
    (far : ∀ i ∈ contacts y, Away L U (2*n) i.val) :
    marginalTV h s t ≤ (contacts y).card*(124/125 : ℝ)^n := by
  classical
  let D := (contacts y) ×ˢ ({y} : Finset (exterior L))
  have cover (i : L) (j : exterior L) (a : latticeDistance i.val j.val = 1) (ne : s j ≠ t j) :
      (i,j) ∈ D := by
    have eq : j = y := by_contra fun h => ne (agree j h)
    subst j
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_attach _ _,a⟩,mem_singleton_self _⟩
  have adj (e) (he : e ∈ D) : latticeDistance e.1.val e.2.val = 1 := by
    obtain ⟨a,b⟩ := mem_product.mp he
    rw [mem_singleton.mp b]
    exact (mem_filter.mp a).2
  have result := many counts h s t hs ht D (fun _ => n) cover adj
    (fun _ he => far _ (mem_product.mp he).1)
  simpa [D] using result

theorem uniform (counts : CountBound) (h : U ⊆ L) (hne : U.Nonempty)
    (s t : Coloring (exterior L)) (y : exterior L)
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (agree : ∀ z, z ≠ y → s z = t z) :
    marginalTV h s t ≤ (125/31 : ℝ) *
      Real.exp (-(Real.log (125/124)/2) * (distanceTo y.val hne : ℝ)) := by
  let d := distanceTo y.val hne
  let n := (d-1)/2
  have far (i) (hi : i ∈ contacts y) : Away L U (2*n) i.val := by
    apply away_of_lattice
    intro x hx
    have le : d ≤ latticeDistance y.val x := min'_le _ _ (mem_image_of_mem _ hx)
    have adj := (mem_filter.mp hi).2
    unfold n
    unfold latticeDistance at *
    omega
  have hd : (d : ℝ) ≤ 2*(n:ℝ)+2 := by
    exact_mod_cast (show d ≤ 2*n+2 by unfold n; omega)
  let c := Real.log (125/124)/2
  have cp : 0 < c := half_pos (Real.log_pos (by norm_num))
  have factor : Real.exp (-2*c) = 124/125 := by
    rw [show -2*c = -Real.log (125/124) by unfold c; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have geom : (124/125 : ℝ)^n ≤ Real.exp (2*c)*Real.exp (-c*d) := by
    rw [← factor, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd cp.le]
  have bound : ((contacts y).card : ℝ) ≤ 4 := by exact_mod_cast at_most_four y
  refine (one counts h s t y hs ht agree n far).trans ?_
  refine (mul_le_mul bound geom (by positivity) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,show 2*c = Real.log (125/124) by unfold c; ring, Real.exp_log (by norm_num)]
  exact le_of_eq (congrArg (fun a : ℝ => a * Real.exp (-c*d)) (by norm_num : (4:ℝ)*(125/124) = 125/31))

end
end PC000657.Edge.Intrinsic
#print axioms PC000657.Edge.Intrinsic.uniform
