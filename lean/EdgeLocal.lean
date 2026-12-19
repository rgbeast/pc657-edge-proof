module
public import EdgeFactors
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

/-- Minimal lists can be chosen independently of any exterior realization. -/
abbrev Minimal (v : L) :=
  ∀ g : ↥(grand v), {A : Finset (Fin 5) // A.card = arity v g + 1}

def minimalOf (a : FrozenRow p v) : Minimal v :=
  fun g => ⟨(a.2 g).val,(mem_powersetCard.mp (a.2 g).property).2⟩

def localWeight (p : Pins L) (v : L) (A : Minimal v) (x : Word v) : ℝ :=
  if childOK p v x then ∏ g, factor v x g (A g).val else 0

def localRead (p q : Pins L) (v : L) (A : Minimal v) (F : Word v → Prop)
    [DecidablePred F] :=
  ∑ x, if F x then localWeight p v A x / rootTotal p q v (localWeight p v A) else 0

def localRoot (p q : Pins L) (v : L) (A : Minimal v) (c : Fin 5) :=
  if usable p q v c then localRead p q v A (avoids v (fun _ => c)) else 0

def localUpper (p q : Pins L) (v : L) (A : Minimal v) (s : Schedule v)
    (c b : Fin 5) (j : ℕ) (u : ℝ) :=
  let F := avoids v (s.ban c b j)
  let G := avoids v (s.ban c b (j+1))
  1 - 2*u*Real.sqrt (localRead p q v A (fun x => F x ∧ G x)) +
    u^2 * max (localRead p q v A F) (localRead p q v A G)

def localPrice {o : ℕ} (p q : Pins L) (v : L) (A : Minimal v)
    (ν : Mix (Fin o)) (orders : Fin o → Schedule v) (u : ℝ) (c b : Fin 5) :=
  ν.E fun k => ∑ j ∈ range (orders k).n,
    (degree (L.erase v.val) ((orders k).site j) : ℝ) *
      localUpper p q v A (orders k) c b j u

def rowAt (_e : AtEdge v y p q) (i : Fin (Fintype.card (FrozenRow p v))) : Minimal v :=
  minimalOf (p := p) (v := v) (rowIndex p v i)

theorem project_root (e : AtEdge v y p q) (i : Fin (Fintype.card (FrozenRow p v))) (c : Fin 5) :
    (actualMix e).root c i = localRoot p q v (rowAt e i) c := by
  rfl

theorem project_price {o : ℕ} (e : AtEdge v y p q) (i : Fin (Fintype.card (FrozenRow p v)))
    (ν : Mix (Fin o)) (orders : Fin o → Schedule v) (u : ℝ) (c b : Fin 5) :
    (actualMix e).price ν orders u c b i =
      localPrice p q v (rowAt e i) ν orders u c b := by
  rfl

def RowTests (p q : Pins L) (v : L) (y : exterior L) {o : ℕ}
    (ν : Mix (Fin o)) (orders : Fin o → Schedule v) (m u t l n lo R u₀ : ℝ) : Prop :=
    ∀ A : Minimal v, ∃ (C : Fin 5 → ℝ) (s d : ℝ),
      (∀ j ∈ palette p q v y, 0 ≤ C j) ∧
      (∑ j : ↥(palette p q v y), (C j.val - d)) = 0 ∧
      (∀ z, z = lo ∨ z = R →
        Mix.score m u t l n R (localRoot p q v A (p v y)) (localRoot p q v A (q v y))
          (C (q v y)) d (fun j : ↥(palette p q v y) => localRoot p q v A j.val - s)
          (fun j : ↥(palette p q v y) => C j.val - d) z ≤ -1/125) ∧
      (∀ j, j ≠ p v y → usable p q v j →
        localPrice p q v A ν orders u₀ j (p v y) ≤ C j)

/-- The parameters and orders are chosen before quantifying over the lists.
There are no count coordinates of the original domain in this test. -/
def LocalTest (p q : Pins L) (v : L) (y : exterior L) (r : ℝ) : Prop :=
  ∃ (o : ℕ) (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (m u t l n lo R u₀ : ℝ),
    0 < m ∧ 0 < n ∧ lo ≤ r ∧ r ≤ R ∧
    RowTests p q v y ν orders m u t l n lo R u₀

theorem words_of_local (e : AtEdge v y p q) (h : LocalTest p q v y (imbalance p q v y)) :
    WordCertificate p q v y := by
  obtain ⟨o,ν,orders,m,u,t,l,n,lo,R,u₀,hm,hn,hl,hr,tests⟩ := h
  choose C s d ht using tests
  refine ⟨_,o,actualMix e,ν,orders,fun c i => C (rowAt e i) c,
    fun i => s (rowAt e i),fun i => d (rowAt e i),m,u,t,l,n,lo,R,u₀,hm,hn,hl,hr,?_⟩
  intro i
  simp only [project_root,project_price]
  exact ht (rowAt e i)

def LocalBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → p v y ≠ q v y → usable p q v (p v y) →
    (∃ x ∈ children v, 0 < degree (L.erase v.val) x) →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → LocalTest p q v y r

theorem wordBound_of_local (h : LocalBound) : WordBound := by
  intro L v y p q e ord ne pos active
  have ok : usable p q v (p v y) := by
    by_contra no
    exact pos.ne' (excluded p q v _ no)
  have hb := cavity_lt e.flip
  rw [cavity_symm q p] at hb
  have den := sub_pos.mpr hb
  apply words_of_local e
  apply h v y p q e ne ok active
  · exact div_nonneg (sub_nonneg.mpr (cavity_order e ord)) den.le
  exact (div_le_one den).mpr (sub_le_sub_right (cavity_lt e).le _)

theorem joint_of_local (h : LocalBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_words (wordBound_of_local h)

end
end PC000657.Edge
#print axioms PC000657.Edge.joint_of_local
