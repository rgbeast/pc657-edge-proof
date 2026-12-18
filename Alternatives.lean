module
public import Balance
@[expose] public section
namespace PC000657.Balance
open Finset Transfer
abbrev C := Fin 5
abbrev Pool := Finset C

def pool (c x : C) : Pool := (univ.erase c).erase x
def ways (c d i j x y : C) := pairs ((pool c x).erase i) ((pool d y).erase j)

lemma sizes (c x : C) : 3 ≤ (pool c x).card ∧ (pool c x).card ≤ 4 := by
  unfold pool
  rw [card_erase_eq_ite, card_erase_of_mem (mem_univ _)]
  simp [C]; split <;> decide

lemma allowed (c d i j x y : C) : Allowed (pool c x) (pool d y)
    ((pool c x).erase i) ((pool d y).erase j) := by
  refine ⟨erase_subset .., erase_subset .., (sizes ..).1, (sizes ..).1, ?_, ?_⟩ <;>
    rw [card_erase_eq_ite] <;> split <;> omega

lemma adjacent_bound (X Y : Pool) : pairs X Y + X.card + Y.card ≤ X.card * Y.card + 5 := by
  have h : (X ∪ Y).card ≤ 5 := by simpa [C] using card_le_univ (X ∪ Y)
  have := card_union_add_card_inter X Y
  have := pairs_card X Y
  omega

lemma lower (X Y : Pool) :
    X.card * Y.card ≤ pairs X Y + X.card ∧ X.card * Y.card ≤ pairs X Y + Y.card := by
  have h := pairs_card X Y
  have hx : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
  have hy : (X ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
  omega

lemma extreme {A B X Y Z T : Pool} (a : A.card ≤ 4) (b : B.card ≤ 4)
    (h : Allowed A B X Y) (k : Allowed A B Z T) (e : 3*pairs Z T < pairs X Y) :
    pairs X Y = 7 ∧ pairs Z T = 2 ∧ A.card = 3 ∧ B.card = 3 ∧
    Z.card = 2 ∧ T.card = 2 ∧ Z = T ∧ Y.card = 3 := by
  have x := (card_le_card h.top).trans a
  have y := (card_le_card h.bottom).trans b
  have l' := pairs_card X Y
  have g := count_positive k
  have z : 2 ≤ Z.card := by have := k.top_size; have := k.top_loss; omega
  have t : 2 ≤ T.card := by have := k.bottom_size; have := k.bottom_loss; omega
  obtain ⟨p,q⟩ := lower Z T
  have xz := (card_le_card h.top).trans k.top_loss
  have yt := (card_le_card h.bottom).trans k.bottom_loss
  have sm : Z.card ≤ 2 ∨ T.card ≤ 2 := by
    by_contra! he
    have := Nat.mul_le_mul x y
    have := Nat.mul_le_mul_right T.card (show 3 ≤ Z.card by omega)
    omega
  have f : pairs X Y ≤ 12 := by
    rcases sm with h' | h'
    · have := Nat.mul_le_mul (show X.card ≤ 3 by omega) y; omega
    · have := Nat.mul_le_mul x (show Y.card ≤ 3 by omega); omega
  have z2 : Z.card = 2 := by
    by_contra ne
    have := Nat.mul_le_mul_right T.card (show 3 ≤ Z.card by omega)
    omega
  have t2 : T.card = 2 := by rw [z2] at p; omega
  have a3 : A.card = 3 := by have := k.top_size; have := k.top_loss; omega
  have b3 : B.card = 3 := by have := k.bottom_size; have := k.bottom_loss; omega
  have x3 : X.card ≤ 3 := (card_le_card h.top).trans a3.le
  have y3 : Y.card ≤ 3 := (card_le_card h.bottom).trans b3.le
  have := Nat.mul_le_mul x3 y3
  have := Nat.mul_le_mul_right Y.card x3
  have := ratio h k
  have ze : Z = T := by
    have zt := pairs_card Z T
    rw [z2, t2] at zt
    exact (eq_of_subset_of_card_le (inter_subset_left : Z ∩ T ⊆ Z) (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega))
  exact ⟨by omega, by omega, a3,b3,z2,t2,ze,by omega⟩

lemma compensation (c d i j k l x y r : C) (ne : x ≠ r)
    (bad : 3 * ways c d k l x y < ways c d i j x y) :
    ways c d i j x y = 7 ∧ ways c d k l x y = 2 ∧
    ways c d i j r y + 1 ≤ 3 * ways c d k l r y ∧
    ways c d k l r y + 5 ≤ 3 * ways c d i j r y := by
  obtain ⟨f,g,ac,_,zc,tc,zt,yc⟩ :=
    extreme (sizes ..).2 (sizes ..).2 (allowed c d i j x y) (allowed c d k l x y) bad
  let X := (pool c r).erase i
  let Y := (pool d y).erase j
  let Z := (pool c r).erase k
  let T := (pool d y).erase l
  have xc : x ≠ c := by
    intro e
    subst x
    simp [pool, C] at ac
  have xk : x ≠ k := by
    intro e
    subst k
    rw [erase_eq_of_notMem (by simp [pool])] at zc
    omega
  have xm : x ∈ Z := by simp [Z,pool,xc,xk,ne]
  have xn : x ∉ T := by unfold T; rw [← zt]; simp [pool]
  have lt : (Z ∩ T).card < Z.card := by
    apply card_lt_card
    exact ⟨inter_subset_left, fun h => xn (mem_inter.mp (h xm)).2⟩
  have hy : Y.card = 3 := yc
  have ht : T.card = 2 := tc
  have zx : Z.card ≤ X.card + 1 := card_erase_le.trans (allowed c d i j r y).top_loss
  have hx : 2 ≤ X.card := by
    have := (allowed c d i j r y).top_loss
    have := (sizes c r).1
    unfold X
    omega
  have hz : 2 ≤ Z.card := by
    have := (allowed c d k l r y).top_loss
    have := (sizes c r).1
    unfold Z
    omega
  have xz : X.card ≤ Z.card + 1 := card_erase_le.trans (allowed c d k l r y).top_loss
  have h1 := adjacent_bound X Y
  have h2 := (lower X Y).1
  have h3 := pairs_card Z T
  rw [ht] at h3
  rw [hy] at h1 h2
  refine ⟨f,g,?_,?_⟩
  · change pairs X Y + 1 ≤ 3 * pairs Z T
    omega
  · change pairs Z T + 5 ≤ 3 * pairs X Y
    omega

lemma offset (c d i j k l x y r : C) (ne : x ≠ r)
    (neg : slack (ways c d i j x y) (ways c d k l x y) < 0) :
    0 ≤ slack (ways c d i j x y) (ways c d k l x y) +
        slack (ways c d i j r y) (ways c d k l r y) := by
  rw [slack_min, min_lt_iff] at neg
  rcases neg with e | e
  · have bad : 3 * ways c d i j x y < ways c d k l x y := by
      exact_mod_cast sub_neg.mp e
    obtain ⟨a,b,u,v⟩ := compensation c d k l i j x y r ne bad
    rw [a,b,slack_min,slack_min]
    norm_num
    have u' : (ways c d k l r y : ℝ)+1 ≤ 3 * ways c d i j r y := by exact_mod_cast u
    have v' : (ways c d i j r y : ℝ)+5 ≤ 3 * ways c d k l r y := by exact_mod_cast v
    constructor <;> linarith
  · have bad : 3 * ways c d k l x y < ways c d i j x y := by
      have e' : 3 * (ways c d k l x y : ℝ) < ways c d i j x y := by linarith
      exact_mod_cast e'
    obtain ⟨a,b,u,v⟩ := compensation c d i j k l x y r ne bad
    rw [a,b,slack_min,slack_min]
    norm_num
    have u' : (ways c d i j r y : ℝ)+1 ≤ 3 * ways c d k l r y := by exact_mod_cast u
    have v' : (ways c d k l r y : ℝ)+5 ≤ 3 * ways c d i j r y := by exact_mod_cast v
    constructor <;> linarith

/-- A full suffix is one index. Within a class all colors except one output
color are fixed. Each realizable suffix has another choice of that color. -/
lemma total_slack {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (key : ι → κ) (f g : ι → ℕ) (c d i j k l : C)
    (x y : ι → C)
    (exactCounts : ∀ a, f a ≠ 0 ∨ g a ≠ 0 →
      f a = ways c d i j (x a) (y a) ∧ g a = ways c d k l (x a) (y a))
    (common : ∀ a b, key b = key a → y b = y a)
    (diff : ∀ a b, key b = key a → a ≠ b → x a ≠ x b)
    (live : ∀ a, f a ≠ 0 ∨ g a ≠ 0 → ∃ b, key b = key a ∧ a ≠ b ∧ (f b ≠ 0 ∨ g b ≠ 0)) :
    0 ≤ ∑ a, slack (f a) (g a) := by
  classical
  let tag (a : ι) := (key a, decide (f a ≠ 0 ∨ g a ≠ 0))
  have nz (a) (e : slack (f a) (g a) < 0) : f a ≠ 0 ∨ g a ≠ 0 := by
    by_contra! h
    simp [h.1,h.2,slack] at e
  apply grouped tag
  · intro a e
    obtain ⟨b,h,ne,hb⟩ := live a (nz a e)
    exact ⟨b, Prod.ext h (decide_eq_decide.mpr (iff_of_true hb (nz a e))), ne⟩
  · intro a b he ne e
    have ha := nz a e
    have hb : f b ≠ 0 ∨ g b ≠ 0 := by
      have eq := congrArg Prod.snd he
      exact (decide_eq_decide.mp eq).mpr ha
    have hk : key b = key a := congrArg Prod.fst he
    obtain ⟨h1,h2⟩ := exactCounts a ha
    obtain ⟨h3,h4⟩ := exactCounts b hb
    rw [h1,h2] at e
    rw [h1,h2,h3,h4, common a b hk]
    exact offset c d i j k l _ _ _ (diff a b hk ne) e

end PC000657.Balance
