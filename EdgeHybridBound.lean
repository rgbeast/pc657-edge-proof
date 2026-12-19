module
public import EdgeWingLayerBound
@[expose] public section
namespace PC000657.Edge.Wing.Layers.Hybrid
open Pool Finset
open Private (M bit)

-- A necessary condition for a layer to come from a packed weight.
def possible (s : M) (x : ℕ) :=
  (List.finRange 5).all fun i =>
    decide ((unpack x i = 4 → bit s i = 1) ∧ (unpack x i = 1 → bit s i = 0))

set_option maxHeartbeats 5000000 in
theorem support (x : ℕ) (hx : x ∈ pool22.values) (k : Fin 3) :
    possible (divide x k) x = true := by
  have e : pool22.values.all (fun z => (List.finRange 3).all fun i =>
      possible (divide z i) z) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp e x hx) k (List.mem_finRange k)

def Tests (p : Panel) : Prop :=
  ∀ y ∈ pool11.values, ∀ a ∈ Private.triples, ∀ b ∈ Private.triples,
    ∀ l ∈ masks, ∀ r ∈ masks, (make 3 y l r a b).verify 170 p = true ∨
      ∀ x ∈ pool22.values, ∀ z ∈ pool22.values, possible l x = true → possible r z = true →
        (table 3 x y z a b).verify 170 p = true

theorem bound {bs : List Panel} {p : Panel} (hm : 0 < p.M) (hn : 0 < p.N)
    (ok : Tests p) : FixedBound ⟨K 3,170,bs⟩ p := by
  intro j hj T
  have ej : j = mid 3 := Fin.ext hj
  subst j
  obtain ⟨x,hx,y,hy,z,hz,a,ha,b,hb,e⟩ := represent T pool11 covers11
  by_cases direct : (table 3 x y z a b).verify 170 p = true
  · let F := fun _ : Fin 9 => (table 3 x y z a b).count
    have sp (B) : ∑ i, F i B = 9 * T.icount B := by
      simp [F,e,← T.factorCount_eq]
      rfl
    exact LayerMix.fixed (e := ⟨K 3,170,bs⟩) T F sp p hm hn (fun _ => direct)
  let F := fun i : Fin 3 × Fin 3 => (make 3 y (divide x i.1) (divide z i.2) a b).count
  have sp (B) : ∑ i, F i B = 9 * T.icount B := by
    rw [Fintype.sum_prod_type,← T.factorCount_eq]
    change _ = 9 * (Compact.ofTable T).count B
    rw [← e]
    exact nine hx hz 3 y a b B
  apply LayerMix.fixed (e := ⟨K 3,170,bs⟩) T F sp p hm hn
  intro i
  exact (ok y hy a ha b hb _ ((divide_spec x hx).1 i.1) _ ((divide_spec z hz).1 i.2)).resolve_right
    (fun h => direct (h x hx z hz (support x hx i.1) (support z hz i.2)))

end PC000657.Edge.Wing.Layers.Hybrid
#print axioms PC000657.Edge.Wing.Layers.Hybrid.bound
