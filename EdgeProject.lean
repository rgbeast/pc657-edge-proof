module
public import EdgeWords
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def usable (p q : Pins L) (v : L) (c : Fin 5) := allowed p v c ∨ allowed q v c

theorem excluded (p q : Pins L) (v : L) (c : Fin 5) (h : ¬usable p q v c) :
    cavity p q v c = 0 := by
  have ok (a : Pins L) (σ : Coloring L) (hs : σ ∈ configurations a) :
      allowed a v (σ v) := (show valid a σ from (mem_filter.mp hs).2).2 v
  have empty : (released p q).filter (fun σ => σ v = c) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro σ hs eq
    subst c
    exact h ((mem_union.mp hs).imp (ok p σ) (ok q σ))
  simp [cavity,empty]

theorem usable_of_delta (c : Fin 5) (pos : 0 < delta p q v c) : usable p q v c := by
  have nn : 0 ≤ rootMass q v c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h : 0 < rootMass p v c := nn.trans_lt (sub_pos.mp pos)
  have ne : ((configurations p).filter (fun σ => σ v = c)).Nonempty := by
    by_contra empty
    simp [rootMass,not_nonempty_iff_eq_empty.mp empty] at h
  obtain ⟨σ,hs⟩ := ne
  obtain ⟨hc,eq⟩ := mem_filter.mp hs
  subst c
  exact Or.inl ((show valid p σ from (mem_filter.mp hc).2).2 v)

abbrev Word {L : Finset Vertex} (v : L) := Coloring (children v)

variable {W O : Type} [Fintype W] [Fintype O]

structure WordMix (p q : Pins L) (v : L) (W : Type) [Fintype W] where
  μ : Mix W
  f : Word v → W → ℝ
  pos : ∀ x i, 0 ≤ f x i
  matchWord : ∀ x, μ.E (f x) = (wordCount p v x : ℝ) / (released p q).card

namespace WordMix
variable (A : WordMix p q v W)

def read (F : Word v → Prop) [DecidablePred F] (i : W) :=
  ∑ x, if F x then A.f x i else 0

theorem read_eq (F : Word v → Prop) [DecidablePred F] :
    A.μ.E (A.read F) =
    ((∑ x, if F x then wordCount p v x else 0 : ℕ) : ℝ) / (released p q).card := by
  unfold read
  rw [Mix.swap (f := fun x i => if F x then A.f x i else 0),Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases h : F x
  · simp only [h,ite_true,A.matchWord]
  · simp only [h,ite_false,Mix.const,Nat.cast_zero,zero_div]

def root (c : Fin 5) (i : W) :=
  if usable p q v c then A.read (avoids v (fun _ => c)) i else 0

theorem root_eq (e : AtEdge v y p q) (c : Fin 5) :
    A.μ.E (A.root c) = cavity p q v c := by
  unfold root
  by_cases h : usable p q v c
  · simp only [h,ite_true]
    rw [read_eq,cavity,released_count e c h]
  · simp only [h,ite_false,Mix.const,excluded p q v c h]

def step (s : Schedule v) (c b : Fin 5) (j : ℕ) : StepData W where
  x := A.read (avoids v (s.ban c b j))
  y := A.read (avoids v (s.ban c b (j+1)))
  m := A.read (fun x => avoids v (s.ban c b j) x ∧ avoids v (s.ban c b (j+1)) x)

theorem step_eq (s : Schedule v) (c b : Fin 5) (j : ℕ) :
    (A.step s c b j).represents A.μ (released p q).card
      (s.state p c b j) (s.state p c b (j+1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold step read
    exact sum_nonneg fun x _ => ite_nonneg (A.pos x i) le_rfl
  · rw [switched_count]; exact A.read_eq _
  · rw [switched_count]; exact A.read_eq _
  · rw [overlap_count]; exact A.read_eq _


def price (ν : Mix O) (orders : O → Schedule v) (u : ℝ) (c b : Fin 5) (i : W) :=
  ν.E fun o => ∑ j ∈ range (orders o).n,
    (degree (L.erase v.val) ((orders o).site j) : ℝ) *
      (A.step (orders o) c b j).upper u i

end WordMix

def palette (p q : Pins L) (v : L) (y : exterior L) :=
  (other (p v y) (q v y)).filter (usable p q v)

/-- All tests after the word decomposition concern individual rows.
In particular the bounds on each switch are computed from words alone. -/
def WordCertificate (p q : Pins L) (v : L) (y : exterior L) : Prop :=
  ∃ (w o : ℕ) (A : WordMix p q v (Fin w)) (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (C : Fin 5 → Fin w → ℝ) (s d : Fin w → ℝ) (m u t l n lo R u₀ : ℝ),
    0 < m ∧ 0 < n ∧ lo ≤ imbalance p q v y ∧ imbalance p q v y ≤ R ∧
    ∀ i,
      (∀ j ∈ palette p q v y, 0 ≤ C j i) ∧
      (∑ j : ↥(palette p q v y), (C j.val i - d i)) = 0 ∧
      (∀ r, r = lo ∨ r = R →
        Mix.score m u t l n R (A.root (p v y) i) (A.root (q v y) i) (C (q v y) i) (d i)
          (fun j : ↥(palette p q v y) => A.root j.val i - s i)
          (fun j : ↥(palette p q v y) => C j.val i - d i) r ≤ -1/125) ∧
      (∀ j, j ≠ p v y → usable p q v j → A.price ν orders u₀ j (p v y) i ≤ C j i)

theorem rows_of_words (e : AtEdge v y p q) (data : WordCertificate p q v y) :
    HasRows p q v y := by
  obtain ⟨w,o,A,ν,orders,C,s,d,m,u,t,l,n,lo,R,u₀,hm,hn,hl,hr,tests⟩ := data
  refine ⟨w,o,A.μ,ν,orders,palette p q v y,A.root,C,s,d,m,u,t,l,n,lo,R,
    filter_subset _ _,?_,A.root_eq e,?_,?_,hm,hn,hl,hr,fun i => (tests i).2.2.1,?_⟩
  · intro j hj no
    exact excluded p q v j (fun ok => no (mem_filter.mpr ⟨hj,ok⟩))
  · intro j hj
    rw [← A.μ.const 0]
    exact A.μ.mono fun i => (tests i).1 j hj
  · have h : A.μ.E (fun i => ∑ j : ↥(palette p q v y), (C j.val i - d i)) = 0 := by
      have eq (i) := (tests i).2.1
      simp only [eq,Mix.const]
    rw [Mix.swap (f := fun (j : ↥(palette p q v y)) i => C j.val i - d i)] at h
    simpa only [Mix.sub] using h
  · intro j hj pos
    refine ⟨u₀,fun k => A.step (orders k) j (p v y),fun k i _ => A.step_eq _ _ _ _,?_⟩
    exact fun i => (tests i).2.2.2 j hj (usable_of_delta j pos)

def WordBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → (configurations p).card ≤ (configurations q).card →
    p v y ≠ q v y → 0 < cavity p q v (p v y) →
    (∃ x ∈ children v, 0 < degree (L.erase v.val) x) → WordCertificate p q v y

theorem rows_of_wordBound (words : WordBound) : RowBound :=
  fun v y p q e ord ne pos active => rows_of_words e (words v y p q e ord ne pos active)

theorem joint_of_words (words : WordBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_rows (rows_of_wordBound words)

end
end PC000657.Edge
#print axioms PC000657.Edge.WordMix.root_eq
#print axioms PC000657.Edge.WordMix.step_eq
#print axioms PC000657.Edge.joint_of_words
