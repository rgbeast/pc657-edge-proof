module
public import EdgeMass
public import EdgePath
@[expose] public section
namespace PC000657.Edge
open Finset
noncomputable section
variable {L M U : Finset Vertex}

/-- A route is a sequence of individual switches around the deleted vertex.
Its price depends only on partition counts and degrees. -/
def Route (v : Vertex) (a b : Pins M) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (P : ℕ → Pins M) (x : ℕ → Vertex),
    P 0 = a ∧ (∀ i j, latticeDistance i.val j.val = 1 → P n i j = b i j) ∧
    (∀ i < n, x i ∈ M ∧ latticeDistance (x i) v = 1 ∧ One (x i) (P i) (P (i+1))) ∧
    (∑ i ∈ range n, loss (P i) (P (i+1)) * degree M (x i)) ≤ B

def Budget (p q : Pins L) (v : L) (y : exterior L) : Prop :=
  ∃ B : Fin 5 → ℝ,
    (∀ c, c ≠ p v y → 0 < delta p q v c →
      Route v.val (after p v c) (after p v (p v y)) (B c)) ∧
    (∑ c ∈ univ.erase (p v y), delta p q v c * B c) ≤ 124/125

def CountBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → (configurations p).card ≤ (configurations q).card → Budget p q v y

theorem two_hops (v x z : Vertex) (hx : latticeDistance x v = 1)
    (hz : latticeDistance z x = 1) (ne : z ≠ v) : latticeDistance v z = 2 := by
  rw [Ne,Prod.ext_iff] at ne
  unfold latticeDistance at *
  omega

theorem along {v : Vertex} {a b : Pins M} {B : ℝ} (route : Route v a b B)
    (absent : v ∉ M) (h : U ⊆ M) (far : ∀ x ∈ U, 2 ≤ latticeDistance v x)
    (K : ℝ) (hK : 0 ≤ K)
    (bound : ∀ {N : Finset Vertex} (sub : U ⊆ N), N ⊆ M → ∀ w ∈ N,
        latticeDistance v w = 2 → ∀ r s : Pins N, One w r s →
        dist (law sub r) (law sub s) ≤ K) :
    dist (law h a) (law h b) ≤ B*K := by
  obtain ⟨n,P,x,rfl,stop,steps,cost⟩ := route
  rw [← same h (P n) b stop]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost hK)
  rw [sum_mul]
  refine path n (fun i => law h (P i))
    (fun i => loss (P i) (P (i+1)) * degree M (x i) * K) ?_
  intro i hi
  obtain ⟨hm,hx,e⟩ := steps i hi
  have sub : U ⊆ M.erase (x i) := by
    intro z hz
    refine mem_erase.mpr ⟨?_,h hz⟩
    intro eq
    subst z
    have := far _ hz
    rw [Strip.rev hx] at this
    omega
  apply child_bound ⟨x i,hm⟩ _ _ e sub K
  intro z hz adj
  have ne : z ≠ v := fun eq => absent (eq ▸ mem_of_mem_erase hz)
  exact bound sub (erase_subset ..) z hz (two_hops v (x i) z hx adj ne)

theorem twoStep_of_counts (counts : CountBound) : TwoStep := by
  intro L U h v hv p q edge far K hK bound
  let i : L := ⟨v,hv⟩
  have sub : U ⊆ L.erase v := by
    intro x hx
    refine mem_erase.mpr ⟨?_,h hx⟩
    intro eq
    subst x
    have := far v hx
    simp [latticeDistance] at this
  obtain ⟨y,ey⟩ := edge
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
    apply along (routes c ne pos) (notMem_erase _ _) sub far K hK
    intro N hN smaller
    exact bound hN (smaller.trans (erase_subset ..))
  rcases le_total (configurations p).card (configurations q).card with le|le
  · exact aux p q ey le
  have sym : dist (law h p) (law h q) = dist (law h q) (law h p) := by
    unfold dist
    exact congrArg _ (sum_congr rfl fun _ _ => abs_sub_comm ..)
  rw [sym]
  exact aux q p (AtEdge.flip ey) le

theorem joint_of_counts (counts : CountBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_twoStep (twoStep_of_counts counts)

end
end PC000657.Edge
#print axioms PC000657.Edge.twoStep_of_counts
#print axioms PC000657.Edge.joint_of_counts
