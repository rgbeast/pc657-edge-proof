module
public import EdgeIntrinsicTarget
@[expose] public section
namespace PC000657.Edge.Intrinsic
open Finset
noncomputable section
variable {L U : Finset Vertex}

/-- A walk ending in U. Every step lands inside L. -/
inductive Walk (L U : Finset Vertex) : Vertex → ℕ → Prop where
  | stop {v} (hit : v ∈ U) : Walk L U v 0
  | step {v w n} (inside : w ∈ L) (adj : latticeDistance w v = 1)
      (rest : Walk L U w n) : Walk L U v (n+1)

theorem away_iff {k : ℕ} {v : Vertex} :
    Away L U k v ↔ ∀ m, Walk L U v m → k ≤ m := by
  induction k generalizing v with
  | zero => exact ⟨fun _ _ _ => Nat.zero_le _,fun _ => trivial⟩
  | succ k ih =>
    rw [Away]
    constructor
    · rintro ⟨no,next⟩ m walk
      cases walk with
      | stop hit => exact (no hit).elim
      | step inside adj rest => exact Nat.succ_le_succ ((ih.mp (next _ inside adj)) _ rest)
    intro lower
    refine ⟨fun hit => Nat.not_succ_le_zero _ (lower 0 (.stop hit)),?_⟩
    intro x hx adj
    exact ih.mpr fun m rest => Nat.le_of_succ_le_succ (lower _ (.step hx adj rest))

theorem walks (counts : CountBound) (h : U ⊆ L) (s t : Coloring (exterior L))
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (D : Finset (L × exterior L)) (d : L × exterior L → ℕ)
    (cover : ∀ i j, latticeDistance i.val j.val = 1 → s j ≠ t j → (i,j) ∈ D)
    (adj : ∀ e ∈ D, latticeDistance e.1.val e.2.val = 1)
    (lower : ∀ e ∈ D, ∀ m, Walk L U e.1.val m → d e ≤ m) :
    marginalTV h s t ≤ ∑ e ∈ D, (124/125 : ℝ)^(d e / 2) := by
  apply many counts h s t hs ht D (fun e => d e / 2) cover adj
  intro e he
  exact away_iff.mpr fun m path => (Nat.mul_div_le (d e) 2).trans (lower e he m path)

theorem separated (counts : CountBound) (h : U ⊆ L) (s t : Coloring (exterior L))
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (D : Finset (L × exterior L))
    (cover : ∀ i j, latticeDistance i.val j.val = 1 → s j ≠ t j → (i,j) ∈ D)
    (adj : ∀ e ∈ D, latticeDistance e.1.val e.2.val = 1)
    (apart : ∀ e ∈ D, ∀ m, ¬ Walk L U e.1.val m) :
    marginalTV h s t = 0 := by
  have b (n : ℕ) : marginalTV h s t ≤ D.card * (124/125 : ℝ)^n := by
    have bound := many counts h s t hs ht D (fun _ => n) cover adj
      (fun e he => away_iff.mpr fun m path => (apart e he m path).elim)
    simpa using bound
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 124/125) (by norm_num)).const_mul (D.card : ℝ)
  rw [mul_zero] at lim
  exact le_antisymm (ge_of_tendsto' lim b) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))

end
end PC000657.Edge.Intrinsic
#print axioms PC000657.Edge.Intrinsic.walks
#print axioms PC000657.Edge.Intrinsic.separated
