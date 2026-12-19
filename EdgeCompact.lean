module
public import EdgeCanonical
@[expose] public section
namespace PC000657.Edge
open Finset
variable {c : CaseKey} {j : Pos c}

abbrev Weights := Fin 5 → ℕ

def weightChoices (n d : ℕ) : List Weights :=
  ((armsAt n d).map FixedTable.iarm).dedup

theorem weights_spec (n d : ℕ) (w : Weights) :
    w ∈ weightChoices n d ↔ ∃ ms, CodeOK n d ms ∧ FixedTable.iarm ms = w := by
  simp only [weightChoices,List.mem_dedup,List.mem_map,mem_armsAt]

structure Compact (j : Pos c) where
  weight : Pos c → Weights
  diag : Pos c → Fin 32

namespace Compact

def ofTable (T : FixedTable j) : Compact j :=
  ⟨fun i => FixedTable.iarm (T.masks i),T.diag⟩

def visitRows (j : Pos c) (f : Compact j → Bool) :=
  visit c.k (fun _ => Weights)
    (fun i => weightChoices (3-incidence j i) (c.deg i-incidence j i)) fun w =>
    visit c.k (fun i => {m // goodDiag j i m}) (diagChoices j) fun z =>
      f ⟨w,fun i => (z i).val⟩

theorem rows_spec (j : Pos c) (f : Compact j → Bool) :
    visitRows j f = true ↔ ∀ T : FixedTable j, f (ofTable T) = true := by
  simp only [visitRows,visit_spec,weights_spec]
  constructor
  · intro h T
    have hd (i) : goodDiag j i (T.diag i) := by
      unfold goodDiag
      split
      · subst i; exact T.center
      next ne => exact T.edge i ne
    exact h _ (fun i => ⟨_,T.arm i,rfl⟩) (fun i => ⟨_,hd i⟩) (fun i => diag_cover _ _ _)
  intro h w hw z _
  choose ms ok eq using hw
  rw [← funext eq]
  exact h (assemble j (fun i => ⟨ms i,ok i⟩) z)

def count (T : Compact j) (B : Pos c → Fin 5 → Bool) :=
  let w := fun i a => if B i a then T.weight i a else 0
  let msg := fun i => FixedTable.message (T.diag i) (w i)
  ∑ b, w j b * ∏ i ∈ outerPos j, msg i b

def column (T : Compact j) (a : Fin 5) :=
  ∑ i : Pos c, 32^i.val * (2 * T.weight i a +
    if a ∈ colors (T.diag i) then 1 else 0)

def ordered (T : Compact j) :=
  let pair := fun a b : Fin 5 =>
    decide (a ∈ remaining c.mask → b ∈ remaining c.mask → T.column b ≤ T.column a)
  pair 2 3 && pair 3 4 && pair 2 4

theorem ordered_iff (T : FixedTable j) :
    (ofTable T).ordered = true ↔ T.canonical = true := by
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq,FixedTable.canonical,
    List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨⟨p,q⟩,r⟩ a b ha hb lt
    have ge (x : Fin 5) (hx : x ∈ remaining c.mask) : 2 ≤ x.val := by
      simp only [remaining,mem_filter,other,mem_erase,mem_univ] at hx
      omega
    have ga := ge _ ha
    have gb := ge _ hb
    rcases show (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 2 ∧ b = 4) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p ha hb
    · exact q ha hb
    exact r ha hb
  intro h
  exact ⟨⟨fun a b => h _ _ a b (by decide),fun a b => h _ _ a b (by decide)⟩,
    fun a b => h _ _ a b (by decide)⟩

def verify (T : Compact j) := FixedTable.verifyUsing (c := c) T.count

theorem verify_eq (T : FixedTable j) : (ofTable T).verify = T.verify :=
  T.factorVerify_eq

def check (j : Pos c) (U : ℕ) (bs : List Panel) :=
  visitRows j fun T => !T.ordered || bs.all (T.verify U)

theorem check_spec (j : Pos c) (U : ℕ) (bs : List Panel) :
    check j U bs = true ↔ ∀ b ∈ bs, ∀ T : FixedTable j, T.verify U b = true := by
  rw [check,rows_spec]
  simp only [Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,verify_eq]
  constructor
  · intro h b hb
    apply (FixedTable.canonical_complete j U b).mp
    intro T ht
    exact (h T).resolve_left (by rw [(ordered_iff T).mpr ht]; decide) b hb
  exact fun h T => Or.inr fun b hb => h b hb T

end Compact
end PC000657.Edge
#print axioms PC000657.Edge.Compact.check_spec
