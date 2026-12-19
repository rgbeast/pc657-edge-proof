module
public import EdgeArms
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

theorem separate_sum (j : Kid v) (H : Fin 5 → ℝ) (W : Kid v → Fin 5 → Fin 5 → ℝ) :
    (∑ x : Word v, H (x j) * ∏ i ∈ wings j, W i (x j) (x i)) =
    ∑ b, H b * ∏ i ∈ wings j, ∑ a, W i b a := by
  let K (b : Fin 5) (i : Kid v) (a : Fin 5) :=
    if i = j then (if a = b then H b else (0 : ℝ)) else W i b a
  have expand (b : Fin 5) : H b * (∏ i ∈ wings j, ∑ a, W i b a) =
      ∑ x : Word v, ∏ i, K b i (x i) := by
    rw [← Fintype.prod_sum,← mul_prod_erase _ _ (mem_univ j)]
    have eq : ∑ a, K b j a = H b := by simp [K]
    rw [eq]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [K,(mem_erase.mp hi).1]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (x j)]
  · rw [← mul_prod_erase _ _ (mem_univ j)]
    have eq : K (x j) j (x j) = H (x j) := by simp [K]
    rw [eq]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [K,(mem_erase.mp hi).1]
  · intro b _ ne
    apply prod_eq_zero (mem_univ j)
    simp [K,Ne.symm ne]
  simp

def starSum (p : Pins L) (A : Minimal v) (j : Kid v) (B : Kid v → Fin 5 → Prop) : ℝ :=
  ∑ b, (if B j b then armWeight p A j b else 0) *
    ∏ i ∈ wings j, ∑ a, if B i a then wingWeight p A i j b a else 0

theorem star_sum (p : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (B : Kid v → Fin 5 → Prop) :
    (∑ x : Word v, if ∀ i, B i (x i) then localWeight p v A x else 0) =
    starSum p A j B := by
  unfold starSum
  rw [← separate_sum j (fun b => if B j b then armWeight p A j b else 0)
    (fun i b a => if B i a then wingWeight p A i j b a else 0)]
  apply sum_congr rfl
  intro x _
  split
  next h =>
    rw [star_weight p A x star,ite_eq_left (h j)]
    congr 1
    exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    by_cases e : i = j
    · subst i
      simp [hi]
    rw [prod_eq_zero ((wing_mem _ _).mpr e) (by simp [hi]),mul_zero]

def starZ (p q : Pins L) (A : Minimal v) (j : Kid v) :=
  ∑ c, if usable p q v c then starSum p A j (fun _ a => a ≠ c) else 0

theorem star_total (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j) :
    rootTotal p q v (localWeight p v A) = starZ p q A j := by
  unfold rootTotal starZ
  apply sum_congr rfl
  intro c _
  split
  · rw [← star_sum p A star (fun _ a => a ≠ c)]
    apply sum_congr rfl
    intro x _
    split
    · rename_i h; exact (ite_eq_left h).symm
    · rename_i h; exact (ite_eq_right h).symm
  rfl

theorem read_sum (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (F : Word v → Prop) [DecidablePred F] (B : Kid v → Fin 5 → Prop)
    (eq : ∀ x, F x ↔ ∀ i, B i (x i)) :
    localRead p q v A F = starSum p A j B / starZ p q A j := by
  unfold localRead
  rw [star_total p q A star,← star_sum p A star B,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases h : F x
  · rw [ite_eq_left h,ite_eq_left ((eq x).mp h)]
  rw [ite_eq_right h,ite_eq_right (mt (eq x).mpr h),zero_div]

def oneBan (p : Pins L) (A : Minimal v) (j : Kid v) (b : Vertex → Fin 5) :=
  starSum p A j (fun i a => a ≠ b i.val)

def twoBans (p : Pins L) (A : Minimal v) (j : Kid v) (b c : Vertex → Fin 5) :=
  starSum p A j (fun i a => a ≠ b i.val ∧ a ≠ c i.val)

theorem read_one (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (b : Vertex → Fin 5) :
    localRead p q v A (avoids v b) = oneBan p A j b / starZ p q A j :=
  read_sum p q A star _ (fun i a => a ≠ b i.val) (fun _ => Iff.rfl)

theorem read_two (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (b c : Vertex → Fin 5) :
    localRead p q v A (fun x => avoids v b x ∧ avoids v c x) =
      twoBans p A j b c / starZ p q A j := by
  apply read_sum p q A star _ (fun i a => a ≠ b i.val ∧ a ≠ c i.val)
  intro x
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem upper_star (p q : Pins L) (A : Minimal v) {j : Kid v} (star : Star j)
    (s : Schedule v) (c b : Fin 5) (n : ℕ) (u : ℝ) :
    localUpper p q v A s c b n u =
      let F := s.ban c b n
      let G := s.ban c b (n+1)
      let Z := starZ p q A j
      1 - 2*u*Real.sqrt (twoBans p A j F G / Z) +
        u^2 * max (oneBan p A j F / Z) (oneBan p A j G / Z) := by
  simp only [localUpper,read_two p q A star,read_one p q A star]

end
end PC000657.Edge
#print axioms PC000657.Edge.star_sum
#print axioms PC000657.Edge.star_total
#print axioms PC000657.Edge.upper_star
