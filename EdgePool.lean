module
public import EdgeCompact
@[expose] public section
namespace PC000657.Edge

namespace Pool

def pack (w : Weights) :=
  w 0 + 16 * (w 1 + 16 * (w 2 + 16 * (w 3 + 16 * w 4)))

def unpack (n : ℕ) : Weights := fun i => n / 16^i.val % 16

inductive Tree where
  | leaf
  | node (v : ℕ) (l r : Tree)

def Tree.contains : Tree → ℕ → Bool
  | .leaf, _ => false
  | .node v l r, x =>
    if x = v then true else if x < v then l.contains x else r.contains x

def Tree.values : Tree → List ℕ
  | .leaf => []
  | .node v l r => l.values ++ v :: r.values

theorem Tree.mem {x : ℕ} {t : Tree} (h : t.contains x = true) : x ∈ t.values := by
  induction t with
  | leaf => simp [Tree.contains] at h
  | node v l r left right =>
    rw [Tree.contains] at h
    simp only [Tree.values,List.mem_append,List.mem_cons]
    split at h
    next eq => exact .inr (.inl eq)
    split at h
    · exact .inl (left h)
    exact .inr (.inr (right h))

def covers (n d : ℕ) (t : Tree) :=
  (armsAt n d).all fun ms =>
    let w := FixedTable.iarm ms
    let x := pack w
    t.contains x && (List.finRange 5).all fun i => unpack x i == w i

theorem cover {n d : ℕ} {t : Tree} (h : covers n d t = true)
    (w : Weights) (hw : w ∈ weightChoices n d) :
    ∃ x ∈ t.values, unpack x = w := by
  obtain ⟨ms,ok,rfl⟩ := (weights_spec _ _ _).mp hw
  have p := List.all_eq_true.mp h ms ((mem_armsAt n d ms).mpr ok)
  obtain ⟨v,eq⟩ := Bool.and_eq_true_iff.mp p
  exact ⟨_,Tree.mem v,funext fun i => eq_of_beq (List.all_eq_true.mp eq i (List.mem_finRange _))⟩

end Pool
end PC000657.Edge
#print axioms PC000657.Edge.Pool.cover
