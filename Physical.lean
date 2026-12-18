module
public import Renaming
public import Domino
public import Separator
@[expose] public section
namespace PC000657.Strip.Domino
open Finset
open Tables (W C weight allowedOutput)
variable {L : Finset Vertex} (D : Domino L)

def word (s : Coloring (exterior L)) (a : Coloring D.rest) : W :=
  (a D.output,D.bottom s a)

def incoming (s : Coloring (exterior L)) : W := (s D.i,s D.j)

def eraseBoth (a : Coloring D.rest) : Coloring D.rest := fun x =>
  if x.val = D.v.val ∨ x.val = D.z.val then 0 else a x

lemma uniqueWord (s : Coloring (exterior L)) (a b : Coloring D.rest)
    (e : D.word s a = D.word s b) (k : D.eraseBoth a = D.eraseBoth b) : a = b := by
  funext x
  by_cases hv : x.val = D.v.val
  · rw [show x = D.output from Subtype.ext hv]
    exact congrArg Prod.fst e
  by_cases hz : x.val = D.z.val
  · have m : D.z.val ∈ L := hz ▸ (mem_sdiff.mp x.property).1
    have w : D.bottom s a = D.bottom s b := congrArg Prod.snd e
    simp only [bottom,dite_eq_left m] at w
    rw [show x = (⟨_,mem_sdiff.mpr ⟨m,D.hz⟩⟩ : D.rest) from Subtype.ext hz]
    exact w
  simpa [eraseBoth,hv,hz] using congrFun k x

abbrev Y (s : Coloring (exterior L)) := {a // (fiber D.restrict s a).Nonempty}

def tailKey (s : Coloring (exterior L)) (a : D.Y s) := D.eraseBoth a.val

/-- Conditions needed to identify the exact finite table on a physical suffix. -/
structure Plan (s : Coloring (exterior L)) where
  full : Bool
  t : C
  b : C
  ht : t ≠ s D.c
  hb : full = true → b ≠ s D.d
  future : Coloring D.rest → W
  dummy : ∀ u, full = false → (future u).2 = 0
  legal : ∀ a : D.Y s, allowedOutput full t b (future (D.tailKey s a)) (D.word s a.val)
  extend : ∀ a : D.Y s, ∀ x : W, allowedOutput full t b (future (D.tailKey s a)) x →
    ∃ y : D.Y s, D.word s y.val = x ∧ D.tailKey s y = D.tailKey s a

theorem physical (s u : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (hu : (extensions u).Nonempty) (sh : Shield s u D.block)
    (hc : s D.c = u D.c) (hd : s D.d = u D.d) (hz : D.bottom s = D.bottom u)
    (hp : s D.i ≠ s D.j) (hq : u D.i ≠ u D.j) (P : D.Plan s) :
    marginalTV D.restrict s u ≤ 11/31 := by
  classical
  let T := Set.range (D.tailKey s)
  let rest : D.Y s → T := fun a => ⟨D.tailKey s a,a,rfl⟩
  let f := fun a : D.Y s => D.word s a.val
  let next := fun r : T => P.future r.val
  have common : Shield s u (L \ D.rest) := by
    intro x y he out
    exact sh x y he fun h => out (mem_sdiff.mpr ⟨x.property,fun hx => (mem_sdiff.mp hx).2 h⟩)
  have eq (v : Coloring (exterior L)) (hv : (extensions v).Nonempty)
      (m : Shield s v (L \ D.rest)) (ec : s D.c = v D.c) (ed : s D.d = v D.d)
      (ez : D.bottom s = D.bottom v) (a : D.Y s) :
      weight (s D.c) (s D.d) (D.incoming v) (f a) =
        ((fiber D.restrict v a.val).card : ℝ) := by
    rw [D.count v a.val (same_support _ s v hv m _ a.property)]
    simp only [weight,f,word,incoming,ec,ed,ez]
  have es := eq s hs (fun _ _ _ _ => rfl) rfl rfl rfl
  have eu := eq u hu common hc hd hz
  have zero (v : Coloring (exterior L)) (m : Shield v s (L \ D.rest)) (a : Coloring D.rest)
      (ha : ¬(fiber D.restrict s a).Nonempty) : ((fiber D.restrict v a).card : ℝ) = 0 := by
    have no : ¬(fiber D.restrict v a).Nonempty := fun e => ha (same_support _ _ _ hs m a e)
    simp [not_nonempty_iff_eq_empty.mp no]
  have zs := zero s (fun _ _ _ _ => rfl)
  have zu := zero u (fun x y e h => (common x y e h).symm)
  have norm (v : Coloring (exterior L)) (m : Shield v s (L \ D.rest)) :
      ∑ a : D.Y s, ((fiber D.restrict v a.val).card : ℝ) = (extensions v).card :=
    (on_support D.restrict s _ (zero v m)).trans (counts _ _)
  have ns := norm s (fun _ _ _ _ => rfl)
  have nu := norm u (fun x y e h => (common x y e h).symm)
  have ex (r : T) (x : W) (e : allowedOutput P.full P.t P.b (next r) x) :
      ∃ y, f y = x ∧ rest y = r := by
    obtain ⟨r,a,rfl⟩ := r
    obtain ⟨y,ey,er⟩ := P.extend a x e
    exact ⟨y,ey,Subtype.ext er⟩
  have b := Tables.anyCaps P.full (s D.c) (s D.d) P.t P.b (D.incoming s) (D.incoming u)
    P.ht P.hb hp hq f rest next (fun r => P.dummy r.val) P.legal
    (fun a b e k => Subtype.ext (D.uniqueWord s a.val b.val e (congrArg Subtype.val k))) ex
  simp only [es,eu,ns,nu] at b
  unfold marginalTV
  simp only [mass_eq]
  rw [← on_support D.restrict s _ (fun x hx => by rw [zs x hx,zu x hx]; simp)]
  exact b (Nat.cast_pos.mpr (card_pos.mpr hs)) (Nat.cast_pos.mpr (card_pos.mpr hu))
end PC000657.Strip.Domino
#print axioms PC000657.Strip.Domino.physical
