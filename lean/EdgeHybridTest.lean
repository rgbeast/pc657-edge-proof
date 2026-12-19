module
public import EdgeHybridBound
public import EdgeLayerRight
@[expose] public section
namespace PC000657.Edge.Wing.Layers.Hybrid
open Pool
open Private (M bit)

def column3 (l r a b : M) (y : ℕ) (i : Fin 5) :=
  bit a i + 2*bit l i + 4*unpack y i + 16*(bit b i + 2*bit r i)

def originals (s : M) := pool22.values.filter (possible s)

def good (bs : List Panel) (y : ℕ) (a b : M) (L R : Weights) :=
  bs.all (NatScore.good (cubeStats 3 170 (NatCube.count L (unpack y) R a b)))

def test (bs : List Panel) (r b : M) (y : ℕ) (l a : M) :=
  !(decide (tag l a ≤ tag r b) && Private.sorted (column3 l r a b y)) ||
    good bs y a b (layer l) (layer r) ||
    (originals l).all fun x => (originals r).all fun z =>
      good bs y a b (unpack x) (unpack z)

def piece (bs : List Panel) (p : M × M) :=
  pool11.values.all fun y => masks.all fun l => Private.triples.all (test bs p.1 p.2 y l)

def check (bs : List Panel) := rights.all (piece bs)

def Passed (p : Panel) (y : ℕ) (l r a b : M) : Prop :=
  (make 3 y l r a b).verify 170 p = true ∨
    ∀ x ∈ pool22.values, ∀ z ∈ pool22.values, possible l x = true → possible r z = true →
      (table 3 x y z a b).verify 170 p = true

theorem row_pass {bs : List Panel} (pass : check bs = true)
    {r b l a : M} {y : ℕ} (hr : r ∈ masks) (hb : b ∈ Private.triples)
    (hy : y ∈ pool11.values) (hl : l ∈ masks) (ha : a ∈ Private.triples)
    (o : tag l a ≤ tag r b) (s : Private.sorted (column3 l r a b y) = true)
    {p : Panel} (hp : p ∈ bs) : Passed p y l r a b := by
  have small (i : Fin 5) : bit a i + 2*bit l i + 4*unpack y i < 16 := by
    have e : pool11.values.all (fun n => (List.finRange 5).all fun j =>
        decide (unpack n j ≤ 2)) = true := by decide +kernel
    have w := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp e y hy) i (List.mem_finRange i))
    unfold bit
    split_ifs <;> omega
  have sorted : Private.sorted (lead r b) = true := by
    unfold Private.sorted at s ⊢
    have q := of_decide_eq_true s
    apply decide_eq_true
    unfold column3 at q
    unfold lead
    have x := small 2
    have z := small 3
    omega
  have mem : (r,b) ∈ rights := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,sorted⟩
  have w := List.all_eq_true.mp pass _ mem
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp w y hy) l hl) a ha
  rw [test,decide_eq_true o,s,Bool.true_and,Bool.not_true,Bool.false_or,Bool.or_eq_true] at t
  rcases t with v|v
  · left
    have g := NatScore.good_sound _ p (List.all_eq_true.mp v p hp)
    have eq : NatCube.count (layer l) (unpack y) (layer r) a b =
        Cut.join (c := K 3) (make 3 y l r a b) :=
      NatCube.count_eq (c := K 3) (make 3 y l r a b) ha (.inr hb)
    rw [eq,cubeStats_eq,Cut.stats_eq (c := K 3)] at g
    exact g
  right
  intro x hx z hz fx fz
  have vx := List.all_eq_true.mp v x (List.mem_filter.mpr ⟨hx,fx⟩)
  have vz := List.all_eq_true.mp vx z (List.mem_filter.mpr ⟨hz,fz⟩)
  have g := NatScore.good_sound _ p (List.all_eq_true.mp vz p hp)
  have eq : NatCube.count (unpack x) (unpack y) (unpack z) a b =
      Cut.join (c := K 3) (table 3 x y z a b) :=
    NatCube.count_eq (c := K 3) (table 3 x y z a b) ha (.inr hb)
  rw [eq,cubeStats_eq,Cut.stats_eq (c := K 3)] at g
  exact g

end PC000657.Edge.Wing.Layers.Hybrid
#print axioms PC000657.Edge.Wing.Layers.Hybrid.row_pass
