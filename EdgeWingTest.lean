module
public import EdgeWingOrder
public import EdgePrivateTest
@[expose] public section
namespace PC000657.Edge.Wing
open Pool Finset
open Private (M)
variable {h : ℕ}

def table (h x y z : ℕ) (a b : M) : Cut.Table (K h) where
  weight := ![unpack x,unpack y,unpack z]
  diag := ![a,0,b]

theorem represent (T : FixedTable (mid h)) (t : Tree) (ct : covers 1 (h-2) t = true) :
    ∃ x ∈ pool22.values, ∃ y ∈ t.values, ∃ z ∈ pool22.values, ∃ a ∈ Private.triples,
      ∃ b ∈ Private.triples, table h x y z a b = Compact.ofTable T := by
  have ix : incidence (mid h) 0 = 1 := by rw [incidence,ite_eq_right (by exact (by decide : (0 : Fin 3) ≠ 1)),sides]
  have iz : incidence (mid h) 2 = 1 := by rw [incidence,ite_eq_right (by exact (by decide : (2 : Fin 3) ≠ 1)),sides]
  have iy : incidence (mid h) 1 = 2 := by
    have pair : outerPos (mid h) = {0,2} := by
      change (univ : Finset (Fin 3)).erase 1 = {0,2}
      decide
    simp only [incidence,mid,ite_true,sides]
    rw [show outerPos (c := K h) 1 = {0,2} from pair,sum_pair (by exact (by decide : (0 : Fin 3) ≠ 2))]
  have ax := T.arm 0
  have ay := T.arm 1
  have az := T.arm 2
  rw [ix] at ax
  rw [iy] at ay
  rw [iz] at az
  obtain ⟨x,hx,wx⟩ := cover covers22 (FixedTable.iarm (T.masks 0))
    ((weights_spec _ _ _).mpr ⟨_,ax,rfl⟩)
  obtain ⟨y,hy,wy⟩ := cover ct (FixedTable.iarm (T.masks 1))
    ((weights_spec _ _ _).mpr ⟨_,ay,rfl⟩)
  obtain ⟨z,hz,wz⟩ := cover covers22 (FixedTable.iarm (T.masks 2))
    ((weights_spec _ _ _).mpr ⟨_,az,rfl⟩)
  have edge (i : Pos (K h)) (ne : i ≠ mid h) : T.diag i ∈ Private.triples := by
    rw [Private.triples_ok]
    exact ((T.edge i ne).resolve_left (by simp [sides])).2
  refine ⟨x,hx,y,hy,z,hz,T.diag 0,edge 0 (by exact (by decide : (0 : Fin 3) ≠ 1)),
    T.diag 2,edge 2 (by exact (by decide : (2 : Fin 3) ≠ 1)),?_⟩
  unfold table Compact.ofTable
  congr 1
  · funext i
    change Fin 3 at i
    fin_cases i
    · exact wx
    · exact wy
    exact wz
  funext i
  change Fin 3 at i
  fin_cases i
  · rfl
  · exact T.center.symm
  rfl

def test (h U : ℕ) (bs : List Panel) (z : ℕ) (b : M) (x : ℕ) (a : M) (y : ℕ) :=
  let T := table h x y z a b
  !(decide (label (unpack x) a ≤ label (unpack z) b) && T.ordered) ||
    bs.all (Cut.stats (c := K h) T U).good

def check (h U : ℕ) (bs : List Panel) (t : Tree) :=
  pool22.values.all fun z => Private.triples.all fun b =>
  pool22.values.all fun x => Private.triples.all fun a => t.values.all (test h U bs z b x a)

theorem sound (U : ℕ) (bs : List Panel) (t : Tree) (ct : covers 1 (h-2) t = true)
    (pass : check h U bs t = true) : ∀ b ∈ bs, IntegerChecks ⟨K h,U,bs⟩ b := by
  intro p hp j hj
  have eq : j = mid h := Fin.ext hj
  subst j
  intro T
  obtain ⟨V,ok,can,e⟩ := representative T U
  obtain ⟨x,hx,y,hy,z,hz,a,ha,b,hb,row⟩ := represent V t ct
  have lab : label (unpack x) a ≤ label (unpack z) b := by
    change label ((table h x y z a b).weight 0) ((table h x y z a b).diag 0) ≤
      label ((table h x y z a b).weight 2) ((table h x y z a b).diag 2)
    rw [row]; exact ok
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp pass _ hz) _ hb) _ hx) _ ha) _ hy
  simp only [test,decide_eq_true lab,row,(Compact.ordered_iff V).mpr can,Bool.true_and,
    Bool.not_true,Bool.false_or,Cut.stats_eq,Compact.verify_eq,e] at q
  exact List.all_eq_true.mp q p hp

end PC000657.Edge.Wing
#print axioms PC000657.Edge.Wing.sound
