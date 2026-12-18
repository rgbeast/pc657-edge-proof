module
public import EdgeChecks
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical

def ceilDiv (a b : ℤ) := -((-a) / b)

theorem ceilDiv_le (a b n : ℤ) (hb : 0 < b) : ceilDiv a b ≤ n ↔ a ≤ n*b := by
  rw [ceilDiv,neg_le,Int.le_ediv_iff_mul_le hb,neg_mul,neg_le_neg_iff]

theorem ceil_nat (a b : ℤ) (hb : 0 < b) :
    ⌈(a : ℝ) / b⌉₊ = (ceilDiv a b).toNat := by
  have hr : (0 : ℝ) < b := by exact_mod_cast hb
  have eq (n : ℕ) : ⌈(a : ℝ) / b⌉₊ ≤ n ↔ (ceilDiv a b).toNat ≤ n := by
    rw [Nat.ceil_le,div_le_iff₀ hr,Int.toNat_le,ceilDiv_le _ _ _ hb]
    norm_cast
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

namespace FixedTable
variable {c : CaseKey} {j : Pos c} (T : FixedTable j)

def iarm (ms : List (Fin 32)) (a : Fin 5) :=
  (ms.map fun m => (colors m \ {a}).card).prod

def icount (B : Pos c → Fin 5 → Bool) :=
  ∑ b, (if B j b then iarm (T.masks j) b else 0) *
    ∏ i ∈ outerPos j, ∑ a, if B i a then iarm (T.masks i) a *
      (if T.diag i = 0 then 1 else (colors (T.diag i) \ {a,b}).card) else 0

theorem cast_icount (B : Pos c → Fin 5 → Bool) (P : Pos c → Fin 5 → Prop)
    (eq : ∀ i a, B i a = true ↔ P i a) : (T.icount B : ℝ) = T.count P := by
  simp only [icount,count,iarm,codeWeight,unary,binary,Nat.cast_sum,Nat.cast_prod,
    Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_list_prod,
    List.map_map,Function.comp_def,eq]

def imass (a : Fin 5) :=
  if a ∉ missing c.mask then T.icount (fun _ x => decide (x ≠ a)) else 0
def itotal := ∑ a, T.imass a

theorem cast_imass (a : Fin 5) : (T.imass a : ℝ) = T.mass a := by
  unfold imass mass
  split
  · exact T.cast_icount _ _ (fun _ _ => decide_eq_true_iff)
  simp

theorem cast_itotal : (T.itotal : ℝ) = T.total := by
  simp only [itotal,total,Nat.cast_sum,cast_imass]

def iswitch (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.icount (fun i x => decide (x ≠ switchColor π a n i))

def icommon (π : Orders c) (a : Fin 5) (n : ℕ) :=
  T.icount (fun i x => decide (x ≠ switchColor π a n i ∧ x ≠ switchColor π a (n+1) i))

def inum (π : Orders c) (a : Fin 5) (n U : ℕ) : ℤ :=
  let s := Nat.sqrt (1000^2 * T.icommon π a n * T.itotal)
  50000*(T.itotal : ℤ) - U*(s : ℤ) + 5*(U : ℤ)^2*max (T.iswitch π a n) (T.iswitch π a (n+1))

theorem cast_inum (π : Orders c) (a : Fin 5) (n U : ℕ) :
    (T.inum π a n U : ℝ) = T.numerator π a n U := by
  have eq (k) : (T.iswitch π a k : ℝ) = T.switchMass π a k :=
    T.cast_icount _ _ (fun _ _ => decide_eq_true_iff)
  have com : (T.icommon π a n : ℝ) = T.commonMass π a n :=
    T.cast_icount _ _ (fun _ _ => decide_eq_true_iff)
  have rad : 1000^2 * T.commonMass π a n * T.total =
      ((1000^2 * T.icommon π a n * T.itotal : ℕ) : ℝ) := by
    push_cast
    rw [com,cast_itotal]
    norm_num
  simp only [numerator,rad,Real.nat_floor_real_sqrt_eq_nat_sqrt,inum]
  push_cast
  simp only [eq,cast_itotal]

def icharge (U : ℕ) (a : Fin 5) :=
  (ceilDiv (∑ π : Orders c, ∑ t : Pos c, (c.deg (π t) : ℤ) * T.inum π a t.val U)
    (50 * (Fintype.card (Orders c) : ℤ))).toNat

theorem icharge_eq (U : ℕ) (a : Fin 5) : T.icharge U a = T.charge U a := by
  have hn : (0 : ℤ) < Fintype.card (Orders c) := by exact_mod_cast Fintype.card_pos
  rw [icharge,← ceil_nat _ _ (by positivity),charge]
  push_cast
  simp only [cast_inum]

end FixedTable
end PC000657.Edge
#print axioms PC000657.Edge.FixedTable.icharge_eq
