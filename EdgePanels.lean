module
public import EdgeCoverage
@[expose] public section
namespace PC000657.Edge

structure Panel where
  lo : ℕ
  hi : ℕ
  M : ℕ
  V : ℤ
  T : ℤ
  B : ℤ
  N : ℕ

structure Entry where
  key : CaseKey
  U : ℕ
  panels : List Panel

def chain (a : ℕ) : List Panel → Bool
  | [] => a == 1000
  | b :: bs => decide (a = b.lo ∧ b.lo < b.hi ∧ b.hi ≤ 1000 ∧ 0 < b.M ∧ 0 < b.N)
    && chain b.hi bs

def validEntry (e : Entry) : Bool := decide (e.U ≤ 200) && chain 0 e.panels

theorem chain_cover {a : ℕ} {bs : List Panel} (h : chain a bs = true)
    (ne : a < 1000) {r : ℝ} (lo : a / (1000 : ℝ) ≤ r) (hi : r ≤ 1) :
    ∃ b ∈ bs, 0 < b.M ∧ 0 < b.N ∧ b.lo / (1000 : ℝ) ≤ r ∧ r ≤ b.hi / (1000 : ℝ) := by
  induction bs generalizing a with
  | nil =>
    simp [chain] at h
    omega
  | cons b bs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,_,upper,m,n⟩,rest⟩ := h
    by_cases le : r ≤ b.hi / (1000 : ℝ)
    · exact ⟨b,List.mem_cons_self,m,n,lo,le⟩
    have small : b.hi < 1000 := by
      by_contra! bad
      rw [le_antisymm upper bad] at le
      norm_num at le
      exact le.not_ge hi
    obtain ⟨c,hc,p⟩ := ih rest small (le_of_not_ge le)
    exact ⟨c,List.mem_cons_of_mem _ hc,p⟩

end PC000657.Edge
#print axioms PC000657.Edge.chain_cover
