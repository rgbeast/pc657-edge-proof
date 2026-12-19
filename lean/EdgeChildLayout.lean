module
public import EdgePrivateLayout
public import EdgeChildBudget
@[expose] public section
namespace PC000657.Edge.Private.Child
open Finset Fiber
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {y : exterior L} {p q : Pins L}

def Covered (c : CaseKey) : Prop :=
  (c.d = 3 ∧ ((c.h ≤ 2 ∧ c.l ≤ 1) ∨ (c.l ≤ 2 ∧ c.h ≤ 1))) ∨
  (c.h = 3 ∧ c.l ≤ 2 ∧ c.d ≤ 1) ∨ (c.l = 3 ∧ c.h ≤ 2 ∧ c.d ≤ 1)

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

theorem use_layout {c : CaseKey} (a : Test 2 1)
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
  change (d = 3 ∧ ((h ≤ 2 ∧ l ≤ 1) ∨ (l ≤ 2 ∧ h ≤ 1))) ∨
    (h = 3 ∧ l ≤ 2 ∧ d ≤ 1) ∨ (l = 3 ∧ h ≤ 2 ∧ d ≤ 1) at ok
  rcases ok with ⟨hd,⟨hh,hl⟩|⟨hl,hh⟩⟩|⟨hh,hl,hd⟩|⟨hl,hh,hd⟩
  · exact apply_test a J e ord ne (e0.trans hd) (e1.le.trans hh) (e2.le.trans hl)
  · exact apply_test a ((Equiv.swap 1 2).trans J) e ord ne
      (e0.trans hd) (e2.le.trans hl) (e1.le.trans hh)
  · exact apply_test a (((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans J) e ord ne
      (e1.trans hh) (e2.le.trans hl) (e0.le.trans hd)
  exact apply_test a ((Equiv.swap 0 2).trans J) e ord ne
    (e2.trans hl) (e1.le.trans hh) (e0.le.trans hd)

end
end PC000657.Edge.Private.Child
#print axioms PC000657.Edge.Private.Child.use_layout
