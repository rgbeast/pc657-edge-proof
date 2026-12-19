module
public import EdgeProject
@[expose] public section
namespace PC000657.Edge.Flexible
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {W O : Type} [Fintype W] [Fintype O]
variable {v : L} {y : exterior L} {p q : Pins L}

def StepRows (μ : Mix W) (ν : Mix O) (orders : O → Schedule v)
    (p : Pins L) (c b : Fin 5) (Z : ℝ) (C : W → ℝ) : Prop :=
  ∃ (u : O → ℕ → ℝ) (D : O → ℕ → StepData W),
    (∀ o j, j < (orders o).n → (D o j).represents μ Z
      ((orders o).state p c b j) ((orders o).state p c b (j+1))) ∧
    (∀ i, ν.E (fun o => ∑ j ∈ range (orders o).n,
      (degree (L.erase v.val) ((orders o).site j) : ℝ) * (D o j).upper (u o j) i) ≤ C i)

theorem cost_of_rows (μ : Mix W) (ν : Mix O) (orders : O → Schedule v)
    (p : Pins L) (c b : Fin 5) (Z : ℝ) (hz : 0 < Z) (C : W → ℝ)
    (data : StepRows μ ν orders p c b Z C) :
    ν.E (fun o => (orders o).cost p c b) ≤ μ.E C := by
  obtain ⟨u,D,rep,upper⟩ := data
  let F (o : O) (j : ℕ) (i : W) :=
    (degree (L.erase v.val) ((orders o).site j) : ℝ) * (D o j).upper (u o j) i
  let G (o : O) (i : W) := ∑ j ∈ range (orders o).n, F o j i
  refine le_trans ?_ (μ.mono (f := fun i => ν.E (fun o => G o i)) upper)
  rw [← Mix.exchange μ ν G]
  apply ν.mono
  intro o
  unfold G Schedule.cost
  rw [Mix.over_range]
  apply sum_le_sum
  intro j hj
  unfold F
  rw [Mix.scale,mul_comm]
  exact mul_le_mul_of_nonneg_left ((D o j).estimate μ (u o j) Z hz _ _
    (rep o j (mem_range.mp hj))) (Nat.cast_nonneg _)
def HasRows (p q : Pins L) (v : L) (y : exterior L) : Prop :=
  ∃ (W O : ℕ) (μ : Mix (Fin W)) (ν : Mix (Fin O)) (orders : Fin O → Schedule v)
    (I : Finset (Fin 5)) (z C : Fin 5 → Fin W → ℝ) (s d : Fin W → ℝ)
    (m u t l n lo R : ℝ),
    I ⊆ other (p v y) (q v y) ∧
    (∀ j ∈ other (p v y) (q v y), j ∉ I → cavity p q v j = 0) ∧
    (∀ j, μ.E (z j) = cavity p q v j) ∧
    (∀ j ∈ I, 0 ≤ μ.E (C j)) ∧
    (∑ j : I, (μ.E (C j.val) - μ.E d)) = 0 ∧
    0 < m ∧ 0 < n ∧ lo ≤ imbalance p q v y ∧ imbalance p q v y ≤ R ∧
    (∀ i r, r = lo ∨ r = R →
      Mix.score m u t l n R (z (p v y) i) (z (q v y) i) (C (q v y) i) (d i)
        (fun j : I => z j.val i - s i) (fun j : I => C j.val i - d i) r ≤ -1/125) ∧
    (∀ j, j ≠ p v y → 0 < delta p q v j →
      StepRows μ ν orders p j (p v y) (released p q).card (C j))

theorem budget_of_rows (e : AtEdge v y p q) (ne : p v y ≠ q v y)
    (order : (configurations p).card ≤ (configurations q).card)
    (rows : HasRows p q v y) : Budget p q v y := by
  obtain ⟨W,O,μ,ν,orders,I,z,C,s,d,m,u,t,l,n,lo,R,sub,supp,coords,cp,mean,hm,hn,
    left,right,cert,avg⟩ := rows
  refine ⟨fun j => μ.E (C j),fun j hj hd =>
    Schedule.of_average p j (p v y) ν orders
      (cost_of_rows μ ν orders p j (p v y) _ (release_pos p q) _ (avg j hj hd)),?_⟩
  have ha : μ.E (z (p v y)) < 1 := by rw [coords]; exact cavity_lt e
  have hb := cavity_lt e.flip
  rw [cavity_symm q p] at hb
  have den := sub_pos.mpr hb
  have hr : 0 ≤ imbalance p q v y := div_nonneg (sub_nonneg.mpr (cavity_order e order)) den.le
  have hz (j) : 0 ≤ μ.E (z j) := by
    rw [coords]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ratio : μ.E (z (p v y)) = imbalance p q v y +
      (1-imbalance p q v y)*μ.E (z (q v y)) := by
    rw [coords,coords]
    have eq : imbalance p q v y * (1-cavity p q v (q v y)) =
        cavity p q v (p v y)-cavity p q v (q v y) := div_mul_cancel₀ _ den.ne'
    linarith only [eq]
  have mass : ∑ j : I, μ.E (z j.val) = 1-μ.E (z (p v y))-μ.E (z (q v y)) := by
    have eq := drop_zero p q v _ _ I sub supp (fun _ => 1)
    simp only [mul_one,other_mass p q v ne] at eq
    simpa only [coords] using eq.symm
  have bound := μ.contraction m u t l n _ R hm hn hr right
    (z (p v y)) (z (q v y)) (C (q v y)) s d (fun j : I => z j.val)
    (fun j : I => C j.val) (hz _) ha ratio mass mean
    (sum_nonneg fun j _ => mul_nonneg (hz _) (cp _ j.property))
    (fun i => Mix.endpoints _ _ _ _ _ _ _ _ _ _ _ _ lo _ hm left right
      (cert i lo (.inl rfl)) (cert i R (.inr rfl)))
  rw [mismatch e ne,drop_zero p q v _ _ I sub supp]
  simpa only [coords,imbalance] using bound

def price (A : WordMix p q v W) (ν : Mix O) (orders : O → Schedule v) (u : O → ℕ → ℝ) (c b : Fin 5) (i : W) :=
  ν.E fun o => ∑ j ∈ range (orders o).n,
    (degree (L.erase v.val) ((orders o).site j) : ℝ) *
      (A.step (orders o) c b j).upper (u o j) i

def WordCertificate (p q : Pins L) (v : L) (y : exterior L) : Prop :=
  ∃ (w o : ℕ) (A : WordMix p q v (Fin w)) (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (C : Fin 5 → Fin w → ℝ) (s d : Fin w → ℝ) (m u t l n lo R : ℝ) (u₀ : Fin o → ℕ → ℝ),
    0 < m ∧ 0 < n ∧ lo ≤ imbalance p q v y ∧ imbalance p q v y ≤ R ∧
    ∀ i,
      (∀ j ∈ palette p q v y, 0 ≤ C j i) ∧
      (∑ j : ↥(palette p q v y), (C j.val i - d i)) = 0 ∧
      (∀ r, r = lo ∨ r = R →
        Mix.score m u t l n R (A.root (p v y) i) (A.root (q v y) i) (C (q v y) i) (d i)
          (fun j : ↥(palette p q v y) => A.root j.val i - s i)
          (fun j : ↥(palette p q v y) => C j.val i - d i) r ≤ -1/125) ∧
      (∀ j, j ≠ p v y → usable p q v j → price A ν orders u₀ j (p v y) i ≤ C j i)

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


theorem budget (e : AtEdge v y p q) (ne : p v y ≠ q v y)
    (ord : (configurations p).card ≤ (configurations q).card)
    (data : WordCertificate p q v y) : Budget p q v y :=
  budget_of_rows e ne ord (rows_of_words e data)

end
end PC000657.Edge.Flexible
#print axioms PC000657.Edge.Flexible.budget
