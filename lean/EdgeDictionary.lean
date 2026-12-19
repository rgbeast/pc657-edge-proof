module
public import EdgePools
public import EdgeCompactKernel
@[expose] public section
namespace PC000657.Edge.Pool
variable {c : CaseKey}

structure Dictionary (n d : ℕ) where
  rows : List Weights
  valid : ∀ w ∈ weightChoices n d, w ∈ rows

def certified {n d : ℕ} {t : Tree} (h : covers n d t = true) : Dictionary n d where
  rows := t.values.map unpack
  valid w hw := List.mem_map.mpr (cover h w hw)

def dictionary : (n d : ℕ) → Dictionary n d
  | 1,0 => certified covers10
  | 1,1 => certified covers11
  | 2,0 => certified covers20
  | 2,1 => certified covers21
  | 2,2 => certified covers22
  | 3,0 => certified covers30
  | 3,1 => certified covers31
  | 3,2 => certified covers32
  | 3,3 => certified covers33
  | n,d => ⟨weightChoices n d,fun _ hw => hw⟩

def tables (j : Pos c) (f : Compact j → Bool) :=
  visit c.k (fun _ => Weights)
    (fun i => (dictionary (3-incidence j i) (c.deg i-incidence j i)).rows) fun w =>
    visit c.k (fun i => {m // goodDiag j i m}) (diagChoices j) fun z =>
      f ⟨w,fun i => (z i).val⟩

theorem tables_sound (j : Pos c) (f : Compact j → Bool) (h : tables j f = true) :
    Compact.visitRows j f = true := by
  rw [tables,visit_spec] at h
  rw [Compact.visitRows,visit_spec]
  exact fun w hw => h w fun i => (dictionary _ _).valid _ (hw i)

def check (j : Pos c) (U : ℕ) (bs : List Panel) :=
  tables j fun T => !T.ordered || bs.all (T.verify U)

def entry (e : Entry) :=
  (List.finRange e.key.k).all fun j =>
    if j.val = (if e.key.k = 1 then 0 else 1) then
      check (c := e.key) j e.U e.panels
    else true

theorem entry_sound (e : Entry) (h : entry e = true) : entryCheck e = true := by
  apply (entryCheck_spec e).mpr
  intro b hb j hj
  have q := List.all_eq_true.mp h j (List.mem_finRange _)
  rw [ite_eq_left hj] at q
  exact (Compact.check_spec _ _ _).mp (tables_sound _ _ q) b hb

def arity (k : ℕ) := (book.filter (fun e => e.key.k == k)).all entry

theorem arity_sound (k : ℕ) (h : arity k = true) : checkArity k = true :=
  List.all_eq_true.mpr fun e he => entry_sound _ (List.all_eq_true.mp h e he)

theorem joint (two : arity 2 = true) (three : arity 3 = true) :
    Joint (4/(124/125)) (Real.log (125/124)/2) :=
  joint_of_two_three (arity_sound 2 two) (arity_sound 3 three)

end PC000657.Edge.Pool
#print axioms PC000657.Edge.Pool.joint
