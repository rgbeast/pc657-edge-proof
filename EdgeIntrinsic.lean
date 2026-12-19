module
public import EdgeBudget
@[expose] public section
namespace PC000657.Edge.Intrinsic
open Finset
noncomputable section
variable {L M U : Finset Vertex}

/-- No path of length less than k in L from v reaches U. -/
def Away (L U : Finset Vertex) : ℕ → Vertex → Prop
  | 0, _ => True
  | k+1, v => v ∉ U ∧ ∀ x ∈ L, latticeDistance x v = 1 → Away L U k x

theorem mono {n : ℕ} {v : Vertex} (sub : M ⊆ L) (far : Away L U n v) :
    Away M U n v := by
  induction n generalizing v with
  | zero => trivial
  | succ k ih =>
    rw [Away] at far ⊢
    exact ⟨far.1,fun x hx he => ih (far.2 x (sub hx) he)⟩

theorem alongPath {v : Vertex} {a b : Pins M} {B : ℝ} (route : Route v a b B)
    (h : U ⊆ M) (smaller : M ⊆ L) {n : ℕ} (far : Away L U (2*n+2) v)
    (K : ℝ) (hK : 0 ≤ K)
    (bound : ∀ {N : Finset Vertex} (sub : U ⊆ N), ∀ w ∈ N,
        Away N U (2*n) w → ∀ r s : Pins N, One w r s →
        dist (law sub r) (law sub s) ≤ K) :
    dist (law h a) (law h b) ≤ B*K := by
  obtain ⟨m,P,x,rfl,stop,steps,cost⟩ := route
  rw [← same h (P m) b stop]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost hK)
  rw [sum_mul]
  refine path m (fun i => law h (P i))
    (fun i => loss (P i) (P (i+1)) * degree M (x i) * K) ?_
  intro i hi
  obtain ⟨hm,hx,e⟩ := steps i hi
  rw [Away] at far
  have child := far.2 _ (smaller hm) hx
  rw [Away] at child
  have sub : U ⊆ M.erase (x i) := by
    intro z hz
    exact mem_erase.mpr ⟨fun eq => child.1 (eq ▸ hz),h hz⟩
  apply child_bound ⟨x i,hm⟩ _ _ e sub K
  intro z hz adj
  have rem : M.erase (x i) ⊆ L := (erase_subset ..).trans smaller
  exact bound sub z hz (mono rem (child.2 z (rem hz) adj))

theorem decay (counts : CountBound) (n : ℕ) (h : U ⊆ L) (v : Vertex) (hv : v ∈ L)
    (p q : Pins L) (edge : One v p q) (far : Away L U (2*n) v) :
    dist (law h p) (law h q) ≤ (124/125 : ℝ)^n := by
  induction n generalizing L v with
  | zero => simpa using unit h p q
  | succ n ih =>
    rw [pow_succ']
    rw [Nat.mul_succ] at far
    let i : L := ⟨v,hv⟩
    have sub : U ⊆ L.erase v := by
      rw [Away] at far
      intro x hx
      exact mem_erase.mpr ⟨fun eq => far.1 (eq ▸ hx),h hx⟩
    obtain ⟨y,ey⟩ := edge
    let K := (124/125 : ℝ)^n
    have hK : 0 ≤ K := by unfold K; positivity
    have aux (a b : Pins L) (e : AtEdge i y a b)
        (ord : (configurations a).card ≤ (configurations b).card) :
        dist (law h a) (law h b) ≤ 124/125*K := by
      obtain ⟨B,routes,cost⟩ := counts i y a b e ord
      refine (ordered_bound e ord sub).trans (le_trans ?_ (mul_le_mul_of_nonneg_right cost hK))
      rw [sum_mul]
      apply sum_le_sum
      intro c hc
      have ne := (mem_erase.mp hc).1
      rcases (positive e ord c ne).eq_or_lt with zero|pos
      · rw [← zero,zero_mul,zero_mul,zero_mul]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ pos.le
      apply alongPath (routes c ne pos) sub (erase_subset ..) far K hK
      intro N hN w hw away r s one
      exact ih hN w hw r s one away
    rcases le_total (configurations p).card (configurations q).card with le|le
    · exact aux p q ey le
    have sym : dist (law h p) (law h q) = dist (law h q) (law h p) := by
      unfold dist
      exact congrArg _ (sum_congr rfl fun _ _ => abs_sub_comm ..)
    rw [sym]
    exact aux q p (AtEdge.flip ey) le

end
end PC000657.Edge.Intrinsic
#print axioms PC000657.Edge.Intrinsic.decay
