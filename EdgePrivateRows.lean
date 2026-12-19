module
public import EdgePrivateFreeze
@[expose] public section
namespace PC000657.Edge.Private
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {i : Kid v} {g : Site v} {p q : Pins L}

def extra (i j : Kid v) : ℕ := if j = i then 2 else 1
def mult (S : Finset (Fin 5)) (k : ℕ) := (((S.card-1).choose k : ℕ) : ℝ)⁻¹

theorem expand (S : Finset (Fin 5)) (k : ℕ) (lt : k < S.card) (x : Fin 5) :
    (if x ∈ S then (1:ℝ) else 0) =
    ∑ B : ↥(S.powersetCard (k+1)), mult S k * (if x ∈ B.val then 1 else 0) := by
  rw [← mul_sum]
  have e := expandList S k lt (fun y => if y = x then (1:ℝ) else 0)
  simp only [sum_ite_eq',div_eq_inv_mul] at e
  rw [show (∑ B : ↥(S.powersetCard (k+1)), if x ∈ B.val then (1:ℝ) else 0) =
    ∑ B ∈ S.powersetCard (k+1), if x ∈ B then (1:ℝ) else 0 from
    sum_attach _ (fun B => if x ∈ B then (1:ℝ) else 0)]
  exact e

abbrev Sets (i : Kid v) (S : Kid v → Finset (Fin 5)) :=
  ∀ j, ↥((S j).powersetCard (extra i j+1))

def scale (i : Kid v) (S : Kid v → Finset (Fin 5)) := ∏ j, mult (S j) (extra i j)

def value (i : Kid v) (A : Finset (Fin 5)) (D : Kid v → Finset (Fin 5)) (x : Word v) : ℝ :=
  (∏ j, if x j ∈ D j then (1:ℝ) else 0) * unary A (x i)

theorem expand_row (i : Kid v) (S : Kid v → Finset (Fin 5)) (lt : ∀ j, extra i j < (S j).card)
    (A : Finset (Fin 5)) (x : Word v) :
    (if ∀ j, x j ∈ S j then unary A (x i) else 0) =
      ∑ B : Sets i S, scale i S * value i A (fun j => (B j).val) x := by
  have eq : (if ∀ j, x j ∈ S j then unary A (x i) else 0) =
      (∏ j, if x j ∈ S j then (1:ℝ) else 0) * unary A (x i) := by
    split
    next h => simp [h]
    next no =>
      obtain ⟨j,hj⟩ := not_forall.mp no
      rw [prod_eq_zero (mem_univ j) (ite_eq_right hj),zero_mul]
  rw [eq]
  simp_rw [expand _ _ (lt _) _]
  rw [Fintype.prod_sum,sum_mul]
  exact sum_congr rfl fun B _ => by rw [prod_mul_distrib,mul_assoc]; rfl

abbrev Group (p : Pins L) (g : Site v) := Σ r : FrozenRow p v, Picks (minimalOf r) g

def lists (a : Group p g) := pool p g (fun h => (a.2 h).val)

abbrev Row (p : Pins L) (i : Kid v) (g : Site v) := Σ a : Group p g, Sets i (lists a)

def selected (a : Row p i g) (j : Kid v) := (a.2 j).val
def shell (a : Row p i g) := (minimalOf a.1.1 g).val

def coef (a : Row p i g) := weight p v a.1.1 * scale i (lists a.1)
def data (a : Row p i g) := value i (shell a) (selected a)

theorem row_sum (p : Pins L) (hg : g ∈ own i) (x : Word v) :
    ∑ a : Row p i g, coef a * data a x = (wordCount p v x : ℝ) := by
  rw [← factorization p v x,Fintype.sum_sigma,Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  change _ = weight p v r * localWeight p v (minimalOf r) x
  rw [split_tensor p hg,mul_sum]
  apply sum_congr rfl
  intro z _
  let b : Group p g := ⟨r,z⟩
  have lt (j) : extra i j < (lists b j).card := by
    have h := pool_size p hg (fun t => (z t).val) j
    change _ < (pool p g (fun t => (z t).val) j).card
    unfold extra
    split <;> split at h <;> first | contradiction | omega
  change _ = weight p v r * (if ∀ j, x j ∈ lists b j then unary (minimalOf r g).val (x i) else 0)
  rw [expand_row i _ lt,mul_sum]
  exact sum_congr rfl fun a _ => (mul_assoc _ _ _)

theorem data_nonneg (a : Row p i g) (x : Word v) : 0 ≤ data a x :=
  mul_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _)

theorem data_total (hg : g ∈ own i) (a : Row p i g) (q : Pins L) :
    0 < rootTotal p q v (data a) := by
  obtain ⟨σ,hs⟩ := feasible p
  have hu : usable p q v (σ v) := Or.inl ((show valid p σ from (mem_filter.mp hs).2).2 v)
  have pick (j) : ∃ c ∈ selected a j, c ≠ σ v := by
    have h : (selected a j).card = extra i j + 1 := (mem_powersetCard.mp (a.2 j).property).2
    have hn : 1 < (selected a j).card := by rw [h]; unfold extra; split <;> decide
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp hn
    by_cases e : b = σ v
    · exact ⟨c,hc,by rw [← e]; exact ne.symm⟩
    exact ⟨b,hb,e⟩
  choose x hx hne using pick
  unfold rootTotal
  apply sum_pos'
  · intro c _
    exact ite_nonneg (sum_nonneg fun z _ => ite_nonneg (data_nonneg a z) le_rfl) le_rfl
  refine ⟨σ v,mem_univ _,?_⟩
  rw [ite_eq_left hu]
  apply sum_pos' (fun z _ => ite_nonneg (data_nonneg a z) le_rfl)
  refine ⟨x,mem_univ _,?_⟩
  rw [ite_eq_left (show avoids v (fun _ => σ v) x from hne)]
  have h : (shell a).card = 2 := private_list _ _ _ hg
  have bound := card_le_card_sdiff_add_card (s := shell a) (t := {x i})
  simp only [data,value,hx,ite_true,prod_const_one,one_mul,unary,Nat.cast_pos]
  rw [card_singleton] at bound
  omega

def index (p : Pins L) (i : Kid v) (g : Site v) := (Fintype.equivFin (Row p i g)).symm

def raw (p q : Pins L) (hg : g ∈ own i) : Raw p q v (Fin (Fintype.card (Row p i g))) where
  w n := coef (index p i g n)
  f n := data (index p i g n)
  coeff _ := mul_nonneg (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  pos _ := data_nonneg _
  total _ := data_total hg _ q
  decomp x := ((index p i g).sum_comp (fun a => coef a * data a x)).trans (row_sum p hg x)

end
end PC000657.Edge.Private
#print axioms PC000657.Edge.Private.raw
