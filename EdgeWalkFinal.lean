module
public import EdgeLayerClosed
public import EdgeWalk
public import EdgeHybridAll
@[expose] public section
namespace PC000657.Edge

theorem Refined.case11333 : CaseBound ⟨3,0,1,1,3,3,3⟩ :=
  Refined.hybrid_case Wing.Layers.Hybrid.Run.verified

theorem counts_verified : CountBound :=
  Refined.counts_after_layers Wing.Layers.Hybrid.Run.verified


open Intrinsic
variable {L U : Finset Vertex}

theorem uniform_verified (h : U ⊆ L) (hne : U.Nonempty)
    (s t : Coloring (exterior L)) (y : exterior L)
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (agree : ∀ z, z ≠ y → s z = t z) :
    marginalTV h s t ≤ (125/31 : ℝ) *
      Real.exp (-(Real.log (125/124)/2) * (distanceTo y.val hne : ℝ)) :=
  Intrinsic.uniform counts_verified h hne s t y hs ht agree

theorem walks_verified (h : U ⊆ L) (s t : Coloring (exterior L))
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (D : Finset (L × exterior L)) (d : L × exterior L → ℕ)
    (cover : ∀ i j, latticeDistance i.val j.val = 1 → s j ≠ t j → (i,j) ∈ D)
    (adj : ∀ e ∈ D, latticeDistance e.1.val e.2.val = 1)
    (lower : ∀ e ∈ D, ∀ m, Walk L U e.1.val m → d e ≤ m) :
    marginalTV h s t ≤ ∑ e ∈ D, (124/125 : ℝ)^(d e / 2) :=
  Intrinsic.walks counts_verified h s t hs ht D d cover adj lower

theorem separated_verified (h : U ⊆ L) (s t : Coloring (exterior L))
    (hs : (extensions s).Nonempty) (ht : (extensions t).Nonempty)
    (D : Finset (L × exterior L))
    (cover : ∀ i j, latticeDistance i.val j.val = 1 → s j ≠ t j → (i,j) ∈ D)
    (adj : ∀ e ∈ D, latticeDistance e.1.val e.2.val = 1)
    (apart : ∀ e ∈ D, ∀ m, ¬ Walk L U e.1.val m) :
    marginalTV h s t = 0 :=
  Intrinsic.separated counts_verified h s t hs ht D cover adj apart

end PC000657.Edge
#print axioms PC000657.Edge.Refined.case11333
#print axioms PC000657.Edge.counts_verified
#print axioms PC000657.Edge.uniform_verified
#print axioms PC000657.Edge.walks_verified
#print axioms PC000657.Edge.separated_verified
