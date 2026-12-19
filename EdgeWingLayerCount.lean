module
public import EdgeWingLayers
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Pool Finset
open Private (M)

def make (h y : ℕ) (L R a b : M) : Cut.Table (K h) where
  weight := ![layer L,unpack y,layer R]
  diag := ![a,0,b]

def msg (w : Weights) (a : M) (B : Fin 5 → Bool) (j : Fin 5) :=
  FixedTable.message a (fun i => if B i then w i else 0) j

theorem sum_msg {x : ℕ} (hx : x ∈ pool22.values) (a : M) (B : Fin 5 → Bool) (j : Fin 5) :
    ∑ k, msg (layer (divide x k)) a B j = 3 * msg (unpack x) a B j := by
  simp only [msg,FixedTable.message_eq]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : B i = true
  · simp only [e,↓reduceIte,← sum_mul,(divide_spec x hx).2,mul_assoc]
  simp [e]

theorem nine {x z : ℕ} (hx : x ∈ pool22.values) (hz : z ∈ pool22.values)
    (h y : ℕ) (a b : M) (B : Fin 3 → Fin 5 → Bool) :
    (∑ k, ∑ l, (make h y (divide x k) (divide z l) a b).count B) =
      9 * (table h x y z a b).count B := by
  simp only [Cut.split_count (c := K h)]
  let C := fun j => if B 1 j then unpack y j else 0
  change (∑ k, ∑ l, ∑ j, C j * (msg (layer (divide x k)) a (B 0) j *
    msg (layer (divide z l)) b (B 2) j)) =
      9 * ∑ j, C j * (msg (unpack x) a (B 0) j * msg (unpack z) b (B 2) j)
  simp_rw [show ∀ k : Fin 3, (∑ l, ∑ j, C j * (msg (layer (divide x k)) a (B 0) j *
    msg (layer (divide z l)) b (B 2) j)) =
    ∑ j, C j * (msg (layer (divide x k)) a (B 0) j *
    (3 * msg (unpack z) b (B 2) j)) from by
      intro k
      rw [sum_comm]
      simp only [← mul_sum,sum_msg hz]]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,← sum_mul,sum_msg hx]
  ring

theorem decompose {h : ℕ} (T : FixedTable (mid h)) (t : Tree)
    (ct : covers 1 (h-2) t = true) :
    ∃ y ∈ t.values, ∃ a ∈ Private.triples, ∃ b ∈ Private.triples,
      ∃ L R : Fin 3 → M, (∀ k, L k ∈ masks) ∧ (∀ l, R l ∈ masks) ∧
      ∀ B, (∑ k, ∑ l, (make h y (L k) (R l) a b).count B) = 9 * (Compact.ofTable T).count B := by
  obtain ⟨x,hx,y,hy,z,hz,a,ha,b,hb,e⟩ := represent T t ct
  refine ⟨y,hy,a,ha,b,hb,divide x,divide z,(divide_spec x hx).1,(divide_spec z hz).1,?_⟩
  rw [← e]
  exact nine hx hz h y a b

end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.decompose
