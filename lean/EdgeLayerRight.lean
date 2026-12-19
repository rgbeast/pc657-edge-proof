module
public import EdgeLayerTest
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Private (M bit)
open Pool

def lead (r b : M) (i : Fin 5) := bit b i + 2*bit r i
def rights : List (M × M) :=
  (masks.flatMap fun r => Private.triples.map fun b => (r,b)).filter
    (fun p => Private.sorted (lead p.1 p.2))
def piece (bs : List Panel) (p : M × M) :=
  pool10.values.all fun y => masks.all fun l => Private.triples.all (test bs p.1 p.2 y l)
def reduced (bs : List Panel) := rights.all (piece bs)

theorem small (y : ℕ) (hy : y ∈ pool10.values) (l a : M) (i : Fin 5) :
    bit a i + 2*bit l i + 4*unpack y i < 8 := by
  have e : pool10.values.all (fun n => (List.finRange 5).all fun j =>
      decide (unpack n j ≤ 1)) = true := by decide +kernel
  have w := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp e y hy) i (List.mem_finRange i))
  unfold bit
  split_ifs <;> omega

theorem reduced_sound {bs : List Panel} (pass : reduced bs = true) : check bs = true := by
  unfold check
  simp only [List.all_eq_true]
  intro r hr b hb y hy l hl a ha
  by_cases sort : Private.sorted (column l r a b y) = true
  · have s : Private.sorted (lead r b) = true := by
      unfold Private.sorted at sort ⊢
      have q := of_decide_eq_true sort
      apply decide_eq_true
      unfold column at q
      unfold lead
      have x := small y hy l a 2
      have z := small y hy l a 3
      omega
    have mem : (r,b) ∈ rights := List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,s⟩
    have p := List.all_eq_true.mp pass _ mem
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp p y hy) l hl) a ha
  simp [test,sort]

end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.reduced_sound
