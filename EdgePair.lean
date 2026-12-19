module
public import EdgeDictionary
@[expose] public section
namespace PC000657.Edge.Pair
open Pool

def key (m d h : ℕ) : CaseKey := ⟨2,m,0,0,d,h,0⟩
abbrev mid (m d h : ℕ) : Pos (key m d h) := (1 : Fin 2)

def row (m d h : ℕ) (x y : ℕ) : Compact (mid m d h) :=
  ⟨fun i => unpack (if i.val = 0 then x else y),fun _ => 0⟩

theorem represent (m d h : ℕ) (t u : Tree) (ct : covers 3 d t = true)
    (cu : covers 3 h u = true) (T : FixedTable (mid m d h)) :
    ∃ x ∈ t.values, ∃ y ∈ u.values, row m d h x y = Compact.ofTable T := by
  have a := T.arm (0 : Fin 2)
  have b := T.arm (1 : Fin 2)
  have iz (i : Pos (key m d h)) : incidence (mid m d h) i = 0 := by
    unfold incidence
    split <;> simp [CaseKey.side,key]
  rw [iz (0 : Fin 2)] at a
  rw [iz (1 : Fin 2)] at b
  obtain ⟨x,hx,ex⟩ := cover ct _ ((weights_spec _ _ _).mpr ⟨_,a,rfl⟩)
  obtain ⟨y,hy,ey⟩ := cover cu _ ((weights_spec _ _ _).mpr ⟨_,b,rfl⟩)
  refine ⟨x,hx,y,hy,?_⟩
  unfold row Compact.ofTable
  congr 1
  · funext i
    change Fin 2 at i
    fin_cases i
    · exact ex
    exact ey
  funext i
  by_cases hi : i = mid m d h
  · exact (hi ▸ T.center : T.diag i = 0).symm
  exact ((T.edge i hi).resolve_right (by simp [CaseKey.side,key])).2.symm

def test (m d h U : ℕ) (bs : List Panel) (x y : ℕ) :=
  let R := row m d h x y
  !R.ordered || bs.all (R.verify U)

theorem sound {m d h U : ℕ} {t u : Tree} {bs : List Panel} (ct : covers 3 d t = true)
    (cu : covers 3 h u = true)
    (pass : (t.values.all fun x => u.values.all (test m d h U bs x)) = true) :
    ∀ b ∈ bs, IntegerChecks ⟨key m d h,U,bs⟩ b := by
  intro b hb j hj
  have eq : j = mid m d h := Fin.ext hj
  subst j
  apply (FixedTable.canonical_complete _ _ _).mp
  intro T ht
  obtain ⟨x,hx,y,hy,e⟩ := represent m d h t u ct cu T
  have ok := List.all_eq_true.mp (List.all_eq_true.mp pass x hx) y hy
  simp only [test,e,Compact.verify_eq,(Compact.ordered_iff T).mpr ht,Bool.not_true,
    Bool.false_or] at ok
  exact List.all_eq_true.mp ok b hb

end PC000657.Edge.Pair
#print axioms PC000657.Edge.Pair.sound
