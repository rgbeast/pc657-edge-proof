module
public import EdgeCost
public import EdgeCavity
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace PC000657.Edge
open Finset
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def imbalance (p q : Pins L) (v : L) (y : exterior L) : ℝ :=
  (cavity p q v (p v y) - cavity p q v (q v y)) / (1-cavity p q v (q v y))

/-- The interface between the finite rows and actual lattice counts.
Every switched subset uses the same cavity denominator and mixing law. -/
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

def children (v : L) := (L.erase v.val).filter fun x => latticeDistance x v.val = 1

def canonical (v : L) : Schedule v := by
  let E := Fintype.equivFin ↥(children v)
  let n := Fintype.card ↥(children v)
  refine ⟨n,fun i => if h : i < n then (E.symm ⟨i,h⟩).val else v.val,?_,?_⟩
  · intro i hi
    rw [dite_eq_left hi]
    exact mem_filter.mp (E.symm ⟨i,hi⟩).property
  · intro x hx e
    let u : ↥(children v) := ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    refine ⟨(E u).val,(E u).isLt,?_⟩
    rw [dite_eq_left (E u).isLt,Fin.eta,E.symm_apply_apply]

theorem leaf_budget (p q : Pins L) (v : L) (y : exterior L)
    (leaves : ∀ x ∈ children v, degree (L.erase v.val) x = 0) : Budget p q v y := by
  refine ⟨fun _ => 0,?_,by simp; norm_num⟩
  intro c _ _
  have eq : (canonical v).cost p c (p v y) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [leaves _ (mem_filter.mpr ((canonical v).hit i (mem_range.mp hi))),Nat.cast_zero,mul_zero]
  rw [← eq]
  exact (canonical v).route p c (p v y)

theorem same_budget (p q : Pins L) (v : L) (y : exterior L)
    (eq : configurations p = configurations q) : Budget p q v y := by
  refine ⟨fun _ => 0,?_,by simp; norm_num⟩
  intro c _ pos
  simp [delta,rootMass,eq] at pos

/-- Only the nontrivial cases of the local row enumeration are required. -/
def RowBound : Prop :=
  ∀ {L : Finset Vertex} (v : L) (y : exterior L) (p q : Pins L),
    AtEdge v y p q → (configurations p).card ≤ (configurations q).card →
    p v y ≠ q v y → 0 < cavity p q v (p v y) →
    (∃ x ∈ children v, 0 < degree (L.erase v.val) x) → HasRows p q v y

theorem counts_of_rows (rows : RowBound) : CountBound := by
  classical
  intro L v y p q e ord
  by_cases same : configurations q ⊆ configurations p
  · exact same_budget p q v y (eq_of_subset_of_card_le same ord).symm
  obtain ⟨σ,hq,hp⟩ := not_subset.mp same
  have eq : σ v = p v y := by
    by_contra no
    exact hp (transfer e σ hq no)
  have ne : p v y ≠ q v y := by
    rw [← eq]
    exact (show valid q σ from (mem_filter.mp hq).2).2 v y e.1
  have pos : 0 < cavity p q v (p v y) := by
    apply div_pos _ (release_pos p q)
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_union_right _ hq,eq⟩⟩
  by_cases active : ∃ x ∈ children v, 0 < degree (L.erase v.val) x
  · exact budget_of_rows e ne ord (rows v y p q e ord ne pos active)
  apply leaf_budget
  intro x hx
  exact Nat.eq_zero_of_not_pos (fun h => active ⟨x,hx,h⟩)

theorem joint_of_rows (rows : RowBound) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_counts (counts_of_rows rows)

/-- The original existential conclusion with the outstanding input explicit. -/
theorem ssm_of_rows (rows : RowBound) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Joint C c :=
  conditional (twoStep_of_counts (counts_of_rows rows))

end
end PC000657.Edge
#print axioms PC000657.Edge.budget_of_rows
#print axioms PC000657.Edge.joint_of_rows
#print axioms PC000657.Edge.ssm_of_rows
