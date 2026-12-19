module
public import EdgeEnumerate
@[expose] public section
namespace PC000657.Edge

def singleKey (m d : ℕ) : CaseKey := ⟨1,m,0,0,d,0,0⟩

abbrev sole (m d : ℕ) : Pos (singleKey m d) := (0 : Fin 1)

theorem sole_eq {m d : ℕ} (i : Pos (singleKey m d)) : i = sole m d :=
  Subsingleton.elim (α := Fin 1) _ _

theorem sole_incidence (m d : ℕ) (i : Pos (singleKey m d)) :
    incidence (sole m d) i = 0 := by
  have empty : outerPos (sole m d) = ∅ := by
    ext x
    simp [outerPos,sole_eq x]
  rw [sole_eq i,incidence,ite_eq_left rfl,empty,Finset.sum_empty]

def singleTable (m d : ℕ) (a : {ms // CodeOK 3 d ms}) : FixedTable (sole m d) where
  masks _ := a.val
  diag _ := 0
  arm i := by
    rw [sole_incidence,sole_eq i]
    exact a.property
  center := rfl
  edge i ne := (ne (sole_eq i)).elim

theorem single_cover (m d : ℕ) (T : FixedTable (sole m d)) :
    ∃ a ∈ armChoices 3 d, singleTable m d a = T := by
  have h := T.arm (sole m d)
  rw [sole_incidence] at h
  let a : {ms // CodeOK 3 d ms} := ⟨T.masks (sole m d),h⟩
  have em : (singleTable m d a).masks = T.masks := by
    funext i; rw [sole_eq i]; rfl
  have ed : (singleTable m d a).diag = T.diag := by
    funext i; rw [sole_eq i]; exact T.center.symm
  refine ⟨a,choices_cover a,?_⟩
  generalize singleTable m d a = U at *
  cases T
  cases U
  congr

def singleCheck (m d U : ℕ) (bs : List Panel) :=
  (armChoices 3 d).all fun a => bs.all fun b => (singleTable m d a).verify U b

theorem single_sound {m d U : ℕ} {bs : List Panel} (h : singleCheck m d U bs = true) :
    ∀ b ∈ bs, IntegerChecks ⟨singleKey m d,U,bs⟩ b := by
  intro b hb j _ T
  have hj : j = sole m d := sole_eq j
  subst j
  obtain ⟨a,ha,rfl⟩ := single_cover m d T
  exact List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb

theorem all_blocks {α : Type} {xs : List α} {f : α → Bool} {i n : ℕ}
    (head : ((xs.drop i).take n).all f = true)
    (tail : (xs.drop (i+n)).all f = true) : (xs.drop i).all f = true := by
  rw [← List.take_append_drop n (xs.drop i),List.all_append,List.drop_drop,head,tail]
  rfl

theorem all_start {α : Type} {xs : List α} {f : α → Bool}
    (h : (xs.drop 0).all f = true) : xs.all f = true := by simpa using h

end PC000657.Edge
#print axioms PC000657.Edge.single_sound
