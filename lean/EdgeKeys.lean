module
public import EdgeShapes
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical

structure CaseKey where
  k : ℕ
  mask : ℕ
  e : ℕ
  f : ℕ
  d : ℕ
  h : ℕ
  l : ℕ
  deriving DecidableEq, Repr

def triples : List CaseKey := do
  let e ← [1,0]
  let f ← (List.range (e+1)).reverse
  let d ← List.range' e 3
  let h ← List.range' (e+f) 2
  let l ← List.range' f 3
  if (e = f → d ≤ l) ∧ 0 < d+h+l then
    return ⟨3,0,e,f,d,h,l⟩
  else []

def pairs : List CaseKey := do
  let m ← [16,2]
  let e ← [1,0]
  let d ← List.range' e (4-e)
  let h ← List.range' d (4-d)
  if 0 < d+h then return ⟨2,m,e,0,d,h,0⟩ else []

def singles : List CaseKey := do
  let m ← [16,2,24,18]
  let d ← List.range' 1 3
  return ⟨1,m,0,0,d,0,0⟩

def caseKeys := triples ++ pairs ++ singles

theorem key_count : caseKeys.length = 83 := by decide

set_option maxHeartbeats 1500000 in
theorem distinct_keys : caseKeys.Nodup := by decide +kernel

theorem in_range {x a n : ℕ} (lo : a ≤ x) (hi : x < a+n) :
    x ∈ List.range' a n := by
  exact List.mem_range'.mpr ⟨x-a,by omega,by omega⟩

theorem triple_key {e f d h l : ℕ} (r : TripleRange e f d h l)
    (active : 0 < d+h+l) : CaseKey.mk 3 0 e f d h l ∈ caseKeys := by
  obtain ⟨a,b,c,w,t,u,g,z,tie⟩ := r
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  simp only [triples,List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨e,?_,f,?_,d,in_range c (by omega),h,in_range t (by omega),l,in_range g (by omega),?_⟩
  · simp; omega
  · simp; omega
  rw [ite_eq_left ⟨tie,active⟩]
  exact List.mem_singleton.mpr rfl

theorem pair_key {m e d h : ℕ} (hm : m ∈ [16,2]) (he : e ≤ 1) (ed : e ≤ d)
    (dh : d ≤ h) (hh : h ≤ 3) (active : 0 < d+h) :
    CaseKey.mk 2 m e 0 d h 0 ∈ caseKeys := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  simp only [pairs,List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨m,hm,e,?_,d,in_range ed (by omega),h,in_range dh (by omega),?_⟩
  · simp; omega
  rw [ite_eq_left active]
  exact List.mem_singleton.mpr rfl

theorem single_key {m d : ℕ} (hm : m ∈ [16,2,24,18]) (hd : 0 < d) (le : d ≤ 3) :
    CaseKey.mk 1 m 0 0 d 0 0 ∈ caseKeys := by
  apply List.mem_append.mpr
  right
  simp only [singles,List.bind_eq_flatMap,List.mem_flatMap]
  exact ⟨m,hm,d,in_range hd (by omega),List.mem_singleton.mpr rfl⟩

end PC000657.Edge
#print axioms PC000657.Edge.key_count
#print axioms PC000657.Edge.distinct_keys
