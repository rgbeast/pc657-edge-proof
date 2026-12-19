module
public import EdgeMatrix
@[expose] public section
namespace PC000657.Edge.Linked
open Finset Pool PC000657.Edge.Matrix

abbrev mid (m d h : ℕ) : Pos (key m d h) := (1 : Fin 2)

def row (m d h : ℕ) (x y : ℕ) (z : Fin 32) : Compact (mid m d h) :=
  ⟨fun i => unpack (if i.val = 0 then x else y),fun i => if i.val = 0 then z else 0⟩

def cell (z : Fin 32) (a b : Fin 5) :=
  3 - (if z.val.testBit a.val then 1 else 0) -
    (if z.val.testBit b.val && a != b then 1 else 0)

theorem erase_size (s : Finset (Fin 5)) (a : Fin 5) :
    (s.erase a).card = s.card - if a ∈ s then 1 else 0 := by
  split
  next h => exact card_erase_of_mem h
  next h => rw [erase_eq_of_notMem h,Nat.sub_zero]

theorem cell_eq {z : Fin 32} (hz : (colors z).card = 3) (a b : Fin 5) :
    (colors z \ {a,b}).card = cell z a b := by
  have eq : colors z \ {a,b} = ((colors z).erase a).erase b := by
    ext x
    simp [and_comm,and_assoc,and_left_comm]
  have mem (i : Fin 5) : i ∈ colors z ↔ z.val.testBit i.val = true := by
    simp [colors,missing]
  rw [eq,erase_size,erase_size,hz]
  simp only [cell,mem_erase,mem,Bool.and_eq_true,bne_iff_ne]
  simp only [and_comm,ne_comm]

def matrix (x y : ℕ) (z : Fin 32) : Mat :=
  fun a b => unpack y b * (unpack x a * cell z a b)

theorem count_eq (m d h x y : ℕ) {z : Fin 32} (hz : (colors z).card = 3) :
    (row m d h x y z).count = count (matrix x y z) := by
  have nz : z ≠ 0 := by rintro rfl; exact absurd hz (by decide)
  funext B
  have e : outerPos (mid m d h) = ({0} : Finset (Fin 2)) := by
    change (univ : Finset (Fin 2)).erase 1 = _
    decide
  unfold Compact.count count
  dsimp only
  rw [e,transpose]
  unfold rect
  apply sum_congr rfl
  intro b _
  rw [prod_singleton]
  change (if B 1 b then unpack y b else 0) *
    FixedTable.message z (fun a => if B 0 a then unpack x a else 0) b = _
  rw [FixedTable.message_eq]
  simp only [nz,↓reduceIte,cell_eq hz,ite_mul,zero_mul,mul_sum,mul_ite,mul_zero,matrix]
  cases hb : B 1 b <;> simp

theorem stats_eq (m d h x y U : ℕ) {z : Fin 32} (hz : (colors z).card = 3) :
    (row m d h x y z).verify U = (stats m d h U (matrix x y z)).good := by
  rw [Compact.verify,count_eq _ _ _ _ _ hz,Matrix.stats_eq]

def triples : List (Fin 32) := [7,11,13,14,19,21,22,25,26,28]

theorem triples_spec : ∀ z : Fin 32, z ∈ triples ↔ (colors z).card = 3 := by decide +kernel

theorem represent (m d h : ℕ) (t u : Tree) (ct : covers 2 (d-1) t = true)
    (cu : covers 2 (h-1) u = true) (T : FixedTable (mid m d h)) :
    ∃ x ∈ t.values, ∃ y ∈ u.values, ∃ z ∈ triples, row m d h x y z = Compact.ofTable T := by
  have a := T.arm (0 : Fin 2)
  have b := T.arm (1 : Fin 2)
  have iz (i : Pos (key m d h)) : incidence (mid m d h) i = 1 := by
    have e : outerPos (mid m d h) = ({0} : Finset (Fin 2)) := by
      change (univ : Finset (Fin 2)).erase 1 = _
      decide
    rw [incidence,e,sum_singleton]
    change Fin 2 at i
    fin_cases i <;> rfl
  rw [iz (0 : Fin 2)] at a
  rw [iz (1 : Fin 2)] at b
  obtain ⟨x,hx,ex⟩ := cover ct _ ((weights_spec _ _ _).mpr ⟨_,a,rfl⟩)
  obtain ⟨y,hy,ey⟩ := cover cu _ ((weights_spec _ _ _).mpr ⟨_,b,rfl⟩)
  have hz := ((T.edge (0 : Fin 2) (by change (0 : Fin 2) ≠ 1; decide)).resolve_left (by simp [CaseKey.side,key])).2
  refine ⟨x,hx,y,hy,_,(triples_spec _).mpr hz,?_⟩
  unfold row Compact.ofTable
  congr 1
  · funext i
    change Fin 2 at i
    fin_cases i
    · exact ex
    exact ey
  funext i
  change Fin 2 at i
  fin_cases i
  · rfl
  exact T.center.symm

def label (x y : ℕ) (z : Fin 32) (a : Fin 5) :=
  2 * unpack x a + (if z.val.testBit a.val then 1 else 0) + 64 * unpack y a

theorem label_eq (m d h x y : ℕ) (z : Fin 32) (a : Fin 5) :
    (row m d h x y z).column a = label x y z a := by
  unfold Compact.column
  rw [Fin.sum_univ_two]
  change 1 * (2 * unpack x a + (if a ∈ colors z then 1 else 0)) +
    32 * (2 * unpack y a + (if a ∈ colors 0 then 1 else 0)) = _
  have empty : colors 0 = ∅ := by decide
  simp only [empty,notMem_empty,↓reduceIte,add_zero,one_mul]
  simp only [label,colors,missing,
    mem_filter,mem_univ,true_and]
  ring

def sorted (m x y : ℕ) (z : Fin 32) :=
  let c := label x y z
  decide (c 3 ≤ c 2) && (m == 16 || decide (c 4 ≤ c 3))

theorem sorted_of_ordered {m x y d h : ℕ} {z : Fin 32} (hm : m = 2 ∨ m = 16)
    (o : (row m d h x y z).ordered = true) : sorted m x y z = true := by
  simp only [Compact.ordered,Bool.and_eq_true,decide_eq_true_eq,label_eq] at o
  simp only [sorted,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  rcases hm with rfl|rfl
  · exact ⟨o.1.1 (by decide) (by decide),Or.inr (o.1.2 (by decide) (by decide))⟩
  exact ⟨o.1.1 (by decide) (by decide),Or.inl rfl⟩

def test (m d h U : ℕ) (bs : List Panel) (x y : ℕ) (z : Fin 32) :=
  !sorted m x y z || bs.all (stats m d h U (matrix x y z)).good

theorem sound {m d h U : ℕ} {t u : Tree} {bs : List Panel} (hm : m = 2 ∨ m = 16)
    (ct : covers 2 (d-1) t = true) (cu : covers 2 (h-1) u = true)
    (pass : (t.values.all fun x => u.values.all fun y =>
      triples.all (test m d h U bs x y)) = true) :
    ∀ b ∈ bs, IntegerChecks ⟨key m d h,U,bs⟩ b := by
  intro b hb j hj
  have eq : j = mid m d h := Fin.ext hj
  subst j
  apply (FixedTable.canonical_complete _ _ _).mp
  intro T ht
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := represent m d h t u ct cu T
  have a := sorted_of_ordered hm (show (row m d h x y z).ordered = true by
    rw [e,Compact.ordered_iff]; exact ht)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pass x hx) y hy) z hz
  simp only [test,a,Bool.not_true,Bool.false_or,← stats_eq _ _ _ _ _ _ ((triples_spec _).mp hz),
    e,Compact.verify_eq] at ok
  exact List.all_eq_true.mp ok b hb

end PC000657.Edge.Linked
#print axioms PC000657.Edge.Linked.sound
