module
public import EdgePairZero
public import EdgeMoments
@[expose] public section
namespace PC000657.Edge.Pair
open Pool
variable {m d h : ℕ}

theorem fast_swap (d U Z : ℕ) (x y : Weights) (a : Fin 5) :
    fast d d x y U Z a = fast d d y x U Z a := by
  dsimp only [fast]
  rw [add_comm (_ + _) (_ + _)]
  congr 2 <;> simp only [mul_comm]

theorem direct_swap (m d U : ℕ) (x y : Weights) :
    direct m d d U x y = direct m d d U y x := by
  have mass : directMass m x y = directMass m y x := by
    funext a
    simp only [directMass,mul_comm]
  dsimp only [direct]
  simp only [mass,fast_swap d U _ x y]

def label (x : Weights) := x 0 + 16 * x 1

def orientation (T : FixedTable (mid m d h)) :=
  d = h → label (FixedTable.iarm (T.masks (0 : Fin 2))) ≤
    label (FixedTable.iarm (T.masks (1 : Fin 2)))

def reversed (T : FixedTable (mid m d d)) : FixedTable (mid m d d) where
  masks i := T.masks (flip2 i)
  diag _ := 0
  arm i := by
    have e (k : Pos (key m d d)) : incidence (mid m d d) k = 0 := by
      unfold incidence
      split <;> simp [CaseKey.side,key]
    have deg (k : Pos (key m d d)) : (key m d d).deg k = d := by
      change Fin 2 at k
      fin_cases k <;> rfl
    have q := T.arm (flip2 i)
    rw [e (flip2 i),deg (flip2 i)] at q
    rw [e,deg]
    exact q
  center := rfl
  edge _ _ := Or.inl ⟨by simp [CaseKey.side,key],rfl⟩

theorem reversed_eq (T : FixedTable (mid m d d)) (U : ℕ) (t : Tree)
    (ct : covers 3 d t = true) : (reversed T).verify U = T.verify U := by
  obtain ⟨x,_,y,_,e⟩ := represent m d d t t ct ct T
  have r : row m d d y x = Compact.ofTable (reversed T) := by
    have a := congrArg Compact.weight e
    unfold row Compact.ofTable
    congr 1
    funext i
    change Fin 2 at i
    fin_cases i
    · exact congrFun a (1 : Fin 2)
    exact congrFun a (0 : Fin 2)
  rw [← Compact.verify_eq T,← Compact.verify_eq (reversed T),← r,← e,direct_eq,direct_eq,direct_swap]

theorem orient (T : FixedTable (mid m d h)) (U : ℕ) (t : Tree) (ct : covers 3 d t = true) :
    ∃ V : FixedTable (mid m d h), orientation V ∧ V.verify U = T.verify U := by
  by_cases a : orientation T
  · exact ⟨T,a,rfl⟩
  unfold orientation at a
  push Not at a
  obtain ⟨rfl,b⟩ := a
  exact ⟨reversed T,fun _ => b.le,reversed_eq T U t ct⟩

theorem representative (T : FixedTable (mid m d h)) (U : ℕ) (t : Tree)
    (ct : covers 3 d t = true) :
    ∃ V : FixedTable (mid m d h), orientation V ∧ V.canonical = true ∧ V.verify U = T.verify U := by
  classical
  let S : Set (FixedTable (mid m d h)) := {V | orientation V ∧ V.verify U = T.verify U}
  let _ := finite_tables (mid m d h)
  obtain ⟨W,o,e⟩ := orient T U t ct
  obtain ⟨V,⟨ok,eq⟩,small⟩ := Set.exists_min_image S FixedTable.rankSum (Set.toFinite _) ⟨W,o,e⟩
  refine ⟨V,ok,?_,eq⟩
  simp only [FixedTable.canonical,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  intro a b ha hb ab
  simp only [remaining,Finset.mem_filter,other,Finset.mem_erase,Finset.mem_univ] at ha hb
  let σ := Equiv.swap a b
  obtain ⟨R,r⟩ := FixedTable.rotate V σ
    (Equiv.swap_apply_of_ne_of_ne ha.1.2.1.symm hb.1.2.1.symm)
    (Equiv.swap_apply_of_ne_of_ne ha.1.1.symm hb.1.1.symm)
    (fun x => swap_preserves _ a b x (iff_of_false ha.2 hb.2))
  apply FixedTable.sorted_pair ab r
  apply small R
  have l (i : Fin 2) :
      label (FixedTable.iarm (R.masks i)) = label (FixedTable.iarm (V.masks i)) := by
    have h0 := r.arm i 0
    have h1 := r.arm i 1
    rw [r.zero] at h0
    rw [r.one] at h1
    rw [label,label,h0,h1]
  exact ⟨by unfold orientation; rw [l,l]; exact ok,(funext (r.test U)).trans eq⟩

def activeTest (m d h U : ℕ) (bs : List Panel) (x y : ℕ) :=
  !(sorted m x y && decide (d = h → label (unpack x) ≤ label (unpack y))) ||
    bs.all (Moments.free m d h U (unpack x) (unpack y)).good

theorem active_sound {U : ℕ} {t u : Tree} {bs : List Panel} (hm : m = 2 ∨ m = 16)
    (ct : covers 3 d t = true) (cu : covers 3 h u = true)
    (pass : (t.values.all fun x => u.values.all (activeTest m d h U bs x)) = true) :
    ∀ b ∈ bs, IntegerChecks ⟨key m d h,U,bs⟩ b := by
  intro b hb j hj
  have eq : j = mid m d h := Fin.ext hj
  subst j
  intro T
  obtain ⟨V,ok,can,e⟩ := representative T U t ct
  obtain ⟨x,hx,y,hy,rowEq⟩ := represent m d h t u ct cu V
  have a := sorted_of_ordered hm (show (row m d h x y).ordered = true by
    rw [rowEq,Compact.ordered_iff]; exact can)
  have lab : d = h → label (unpack x) ≤ label (unpack y) := by
    have w := congrArg Compact.weight rowEq
    have w0 : unpack x = FixedTable.iarm (V.masks (0 : Fin 2)) := congrFun w (0 : Fin 2)
    have w1 : unpack y = FixedTable.iarm (V.masks (1 : Fin 2)) := congrFun w (1 : Fin 2)
    rw [w0,w1]
    exact ok
  have q := List.all_eq_true.mp (List.all_eq_true.mp pass x hx) y hy
  simp only [activeTest,a,decide_eq_true lab,Bool.true_and,Bool.not_true,Bool.false_or,
    Moments.free_eq,← direct_eq,rowEq,Compact.verify_eq,e] at q
  exact List.all_eq_true.mp q b hb

end PC000657.Edge.Pair
#print axioms PC000657.Edge.Pair.active_sound
