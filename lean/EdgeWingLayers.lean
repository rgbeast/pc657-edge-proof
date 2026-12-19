module
public import EdgeWingTest
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Pool Finset
open Private (M bit)

def masks := Private.pairs ++ Private.triples

def layer (s : M) : Weights := fun i => 1 + 3 * bit s i

-- Include every weight-four color three times and every weight-two color once.
def divide (x : ℕ) : Fin 3 → M :=
  let f := unpack x
  let part := fun i : Fin 5 => if f i = 4 then 2^i.val else 0
  let s : ℕ := Cut.sum5 part
  let twos := (List.finRange 5).filter (fun i => f i == 2)
  let extra := fun i => ((twos[i]?).map (fun c => 2^c.val)).getD 0
  ![⟨(s+extra 0)%32,by omega⟩,⟨(s+extra 1)%32,by omega⟩,
    ⟨(s+extra 2+extra 3)%32,by omega⟩]

def valid (x : ℕ) :=
  let f := divide x
  (List.finRange 3).all (fun k => masks.contains (f k)) &&
    (List.finRange 5).all (fun i =>
      layer (f 0) i + layer (f 1) i + layer (f 2) i == 3 * unpack x i)

set_option maxHeartbeats 5000000 in
theorem checked : pool22.values.all valid = true := by decide +kernel

theorem divide_spec (x : ℕ) (hx : x ∈ pool22.values) :
    (∀ k, divide x k ∈ masks) ∧
      ∀ i, ∑ k, layer (divide x k) i = 3 * unpack x i := by
  have p := List.all_eq_true.mp checked x hx
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    List.contains_iff_mem,beq_iff_eq] at p
  refine ⟨p.1,fun i => ?_⟩
  rw [Fin.sum_univ_three]
  exact p.2 i

theorem expansion (w : Weights) (hw : w ∈ weightChoices 2 2) :
    ∃ s : Fin 3 → M, (∀ k, s k ∈ masks) ∧ ∀ i, ∑ k, layer (s k) i = 3 * w i := by
  obtain ⟨x,hx,rfl⟩ := cover covers22 w hw
  exact ⟨divide x,divide_spec x hx⟩

end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.expansion
