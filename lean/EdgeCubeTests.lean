module
public import EdgeCubeRows
@[expose] public section
namespace PC000657.Edge.NatCube
open Private (M bit)

def singleTest (U : ℕ) (bs : List Panel) (l t r a b : M) :=
  !Private.sorted (Shared.column l t r a b) ||
    bs.all (NatScore.good (single U (count (fun i => bit l i * (2 - bit b i)) (bit t) (bit r) a 0)))

theorem single_sound {U : ℕ} {bs : List Panel} {l t r a : M}
    (ha : a ∈ Private.triples)
    (ok : Private.pairs.all (singleTest U bs l t r a) = true) :
    Private.pairs.all (OneDiag.test U bs l t r a) = true := by
  unfold OneDiag.test
  apply NatScore.all_sound
  apply List.all_eq_true.mpr
  intro b hb
  have e := List.all_eq_true.mp ok b hb
  let T := OneDiag.table l t r a b
  have eq := count_eq (c := OneDiag.D) T ha (.inl rfl)
  rw [← single_eq U T,← eq]
  exact e

def centerTest (U : Timed.Rates) (bs : List Panel) (l t r a b : M) :=
  !Private.sorted (Shared.column l t r a b) ||
    bs.all (NatScore.good (center U (count (bit l) (fun i => 2 - bit t i) (bit r) a b)))

theorem center_sound {U : Timed.Rates} {bs : List Panel} {l t r a : M}
    (ha : a ∈ Private.triples)
    (ok : Private.triples.all (centerTest U bs l t r a) = true) :
    Private.triples.all (Center.test U bs l t r a) = true := by
  unfold Center.test
  apply NatScore.all_sound
  apply List.all_eq_true.mpr
  intro b hb
  have e := List.all_eq_true.mp ok b hb
  let T := Center.table l t r a b
  have eq := count_eq (c := Center.D) T ha (.inr hb)
  rw [← center_eq U T,← eq]
  exact e

def sharedTest (U : ℕ) (bs : List Panel) (l t r a b : M) :=
  !Private.sorted (Shared.column l t r a b) ||
    bs.all (NatScore.good (shared U (count (bit l) (bit t) (bit r) a b)))

theorem shared_sound {U : ℕ} {bs : List Panel} {l t r a : M}
    (ha : a ∈ Private.triples)
    (ok : Private.triples.all (sharedTest U bs l t r a) = true) :
    Private.triples.all (Shared.test U bs l t r a) = true := by
  unfold Shared.test
  apply NatScore.all_sound
  apply List.all_eq_true.mpr
  intro b hb
  have e := List.all_eq_true.mp ok b hb
  let T := Shared.table l t r a b
  have eq := count_eq (c := Shared.K) T ha (.inr hb)
  rw [← shared_eq U T,← eq]
  exact e

end PC000657.Edge.NatCube
#print axioms PC000657.Edge.NatCube.single_sound
#print axioms PC000657.Edge.NatCube.center_sound
#print axioms PC000657.Edge.NatCube.shared_sound
