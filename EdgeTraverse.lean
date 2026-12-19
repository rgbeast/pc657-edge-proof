module
public import EdgeEnumerate
@[expose] public section
namespace PC000657.Edge

-- Visit functions one at a time, without materializing their Cartesian product.
def visit : (n : ℕ) → (α : Fin n → Type) → ((i : Fin n) → List (α i)) →
    (((i : Fin n) → α i) → Bool) → Bool
  | 0, _, _, f => f (fun i => Fin.elim0 i)
  | n+1, α, xs, f => (xs 0).all fun x =>
      visit n (fun i => α i.succ) (fun i => xs i.succ)
        (fun tail => f (Fin.cases x tail))

theorem visit_spec (n : ℕ) (α : Fin n → Type) (xs : (i : Fin n) → List (α i))
    (f : ((i : Fin n) → α i) → Bool) :
    visit n α xs f = true ↔ ∀ a, (∀ i, a i ∈ xs i) → f a = true := by
  induction n with
  | zero =>
    rw [visit]
    constructor
    · intro h a _
      have eq : a = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      exact eq.symm ▸ h
    exact fun h => h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [visit,List.all_eq_true,ih]
    constructor
    · intro h a ha
      have eq : (Fin.cases (a 0) (fun i => a i.succ) : ∀ i, α i) = a := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [← eq]
      exact h _ (ha 0) _ (fun i => ha i.succ)
    intro h x hx tail ht
    apply h
    intro i
    cases i using Fin.cases
    · exact hx
    exact ht _

variable {c : CaseKey}

def goodDiag (j i : Pos c) (m : Fin 32) : Prop :=
  if i = j then m = 0 else
    (c.side i = 0 ∧ m = 0) ∨ (c.side i = 1 ∧ (colors m).card = 3)

instance (j i : Pos c) (m : Fin 32) : Decidable (goodDiag j i m) := by
  unfold goodDiag
  infer_instance

def diagChoices (j i : Pos c) :=
  ((List.finRange 32).filter fun m => decide (goodDiag j i m)).attachWith
    (goodDiag j i) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem diag_cover (j i : Pos c) (m : {m // goodDiag j i m}) : m ∈ diagChoices j i :=
  (List.mem_attachWith _ _).mpr (List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true m.property⟩)

abbrev ArmAt (j i : Pos c) :=
  {ms // CodeOK (3-incidence j i) (c.deg i-incidence j i) ms}

def assemble (j : Pos c) (a : ∀ i, ArmAt j i) (z : ∀ i, {m // goodDiag j i m}) :
    FixedTable j where
  masks i := (a i).val
  diag i := (z i).val
  arm i := (a i).property
  center := by simpa [goodDiag] using (z j).property
  edge i ne := by simpa [goodDiag,ne] using (z i).property

def visitTables (j : Pos c) (f : FixedTable j → Bool) :=
  visit c.k (ArmAt j) (fun i => armChoices (3-incidence j i) (c.deg i-incidence j i))
    (fun a => visit c.k (fun i => {m // goodDiag j i m}) (diagChoices j)
      (fun z => f (assemble j a z)))

theorem visitTables_spec (j : Pos c) (f : FixedTable j → Bool) :
    visitTables j f = true ↔ ∀ T, f T = true := by
  simp only [visitTables,visit_spec]
  constructor
  · intro h T
    have hd (i) : goodDiag j i (T.diag i) := by
      unfold goodDiag
      split
      · subst i; exact T.center
      next ne => exact T.edge i ne
    exact h (fun i => ⟨_,T.arm i⟩) (fun i => choices_cover _)
      (fun i => ⟨_,hd i⟩) (fun i => diag_cover _ _ _)
  exact fun h _ _ _ _ => h _

def entryCheck (e : Entry) :=
  (List.finRange e.key.k).all fun j =>
    if j.val = (if e.key.k = 1 then 0 else 1) then
      visitTables (c := e.key) j fun T => e.panels.all fun b => T.verify e.U b
    else true

theorem entryCheck_spec (e : Entry) :
    entryCheck e = true ↔ ∀ b ∈ e.panels, IntegerChecks e b := by
  unfold entryCheck
  constructor
  · intro h b hb j hj T
    have q := List.all_eq_true.mp h j (List.mem_finRange _)
    rw [ite_eq_left hj,visitTables_spec] at q
    exact List.all_eq_true.mp (q T) b hb
  intro h
  apply List.all_eq_true.mpr
  intro j _
  by_cases hj : j.val = (if e.key.k = 1 then 0 else 1)
  · rw [ite_eq_left hj,visitTables_spec]
    exact fun T => List.all_eq_true.mpr fun b hb => h b hb j hj T
  rw [ite_eq_right hj]

def checkArity (k : ℕ) := (book.filter (fun e => e.key.k == k)).all entryCheck

theorem checkArity_spec (k : ℕ) : checkArity k = true ↔
    ∀ e ∈ book, e.key.k = k → ∀ b ∈ e.panels, IntegerChecks e b := by
  simp only [checkArity,List.all_eq_true,List.mem_filter,beq_iff_eq,entryCheck_spec,and_imp]

end PC000657.Edge
#print axioms PC000657.Edge.visitTables_spec
#print axioms PC000657.Edge.checkArity_spec
