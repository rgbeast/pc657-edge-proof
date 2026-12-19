module
public import EdgeLayerFixed
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Pool Finset
open Private (M)

def Tests (h U : ℕ) (t : Tree) (b : Panel) : Prop :=
  ∀ y ∈ t.values, ∀ a ∈ Private.triples, ∀ d ∈ Private.triples,
    ∀ l ∈ masks, ∀ r ∈ masks, (make h y l r a d).verify U b = true

theorem fixed_bound {h U : ℕ} {t : Tree} {bs : List Panel} {b : Panel}
    (ct : covers 1 (h-2) t = true) (hm : 0 < b.M) (hn : 0 < b.N)
    (ok : Tests h U t b) : FixedBound ⟨K h,U,bs⟩ b := by
  intro j hj T
  have ej : j = mid h := Fin.ext hj
  subst j
  obtain ⟨y,hy,a,ha,d,hd,L,R,hl,hr,eq⟩ := decompose T t ct
  let F := fun i : Fin 3 × Fin 3 => (make h y (L i.1) (R i.2) a d).count
  have sp (B) : ∑ i, F i B = 9 * T.icount B := by
    rw [Fintype.sum_prod_type,← T.factorCount_eq]
    exact eq B
  exact LayerMix.fixed (e := ⟨K h,U,bs⟩) T F sp b hm hn
    (fun i => ok y hy a ha d hd _ (hl i.1) _ (hr i.2))

end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.fixed_bound
