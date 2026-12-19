module
public import EdgePrivateBudget
@[expose] public section
namespace PC000657.Edge.Private
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

theorem exists_private (I : Ix v) (deg : branch v (I 0) = 3) :
    (own (I 0)).Nonempty := by
  have bound (j : Pos K) (ne : (0 : Pos K) ≠ j) :
      (common (I 0) (I j)).card ≤ 1 := by
    rw [common_size]
    exact shared_le _ _ (I.injective.ne ne)
  have h := card_union_le (common (I 0) (I 1)) (common (I 0) (I 2))
  have b := bound 1 (by decide)
  have c := bound 2 (by decide)
  by_contra no
  have sub : hits (I 0) ⊆ common (I 0) (I 1) ∪ common (I 0) (I 2) := by
    intro g hg
    have bad : ¬ ∀ j : Kid v, g ∈ hits j → j = I 0 :=
      fun all => no ⟨g,(own_iff _ _).mpr ⟨hg,all⟩⟩
    obtain ⟨j,hj⟩ := not_forall.mp bad
    obtain ⟨hit,ne⟩ := not_imp.mp hj
    obtain ⟨k,rfl⟩ := I.surjective j
    change Fin 3 at k
    fin_cases k
    · exact (ne rfl).elim
    · exact mem_union_left _ (mem_inter.mpr ⟨hg,hit⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hg,hit⟩)
  have last := card_le_card sub
  rw [hits_size,deg] at last
  omega

def Covered (c : CaseKey) : Prop :=
  (c.d = 3 ∧ ((c.h ≤ 1 ∧ c.l ≤ 1) ∨ (c.h ≤ 2 ∧ c.l = 0))) ∨
    (c.h = 3 ∧ c.d ≤ 1 ∧ c.l ≤ 1)

def Test (h l : ℕ) := ∃ U bs, chain 0 bs = true ∧ check (Key h l) U bs = true

theorem apply_test {h l : ℕ} (test : Test h l) (I : Ix v)
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y)
    (d : branch v (I 0) = 3) (b : branch v (I 1) ≤ h) (c : branch v (I 2) ≤ l) :
    Budget p q v y := by
  obtain ⟨U,bs,hc,ht⟩ := test
  obtain ⟨g,hg⟩ := exists_private I d
  refine private_budget I hg h l U bs hc ht e ord ne ?_
  intro j
  change Fin 3 at j
  fin_cases j
  · exact d.le
  · exact b
  exact c

theorem use_layout {c : CaseKey} (a : Test 1 1) (b : Test 2 0)
    (e : AtEdge v y p q) (ord : (configurations p).card ≤ (configurations q).card)
    (ne : p v y ≠ q v y) (fit : Layout v c) (k : c.k = 3) (ok : Covered c) :
    Budget p q v y := by
  obtain ⟨n,m,s,t,d,h,l⟩ := c
  change n = 3 at k
  subst n
  obtain ⟨I⟩ := index_layout fit
  let J : Ix v := I.atPos
  have e0 : branch v (J 0) = d := I.deg 0
  have e1 : branch v (J 1) = h := I.deg 1
  have e2 : branch v (J 2) = l := I.deg 2
  change (d = 3 ∧ ((h ≤ 1 ∧ l ≤ 1) ∨ (h ≤ 2 ∧ l = 0))) ∨ (h = 3 ∧ d ≤ 1 ∧ l ≤ 1) at ok
  rcases ok with ⟨hd,⟨hh,hl⟩|⟨hh,hl⟩⟩|⟨hh,hd,hl⟩
  · exact apply_test a J e ord ne (e0.trans hd) (e1.le.trans hh) (e2.le.trans hl)
  · exact apply_test b J e ord ne (e0.trans hd) (e1.le.trans hh) (e2.le.trans hl.le)
  exact apply_test a ((Equiv.swap 0 1).trans J) e ord ne (e1.trans hh)
    (e0.le.trans hd) (e2.le.trans hl)

end
end PC000657.Edge.Private
#print axioms PC000657.Edge.Private.use_layout
