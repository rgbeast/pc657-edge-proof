module
public import Alternatives
@[expose] public section
namespace PC000657.Strip
open Finset Transfer Balance
variable {L : Finset Vertex}

abbrev inside (p : L) : scope L := ⟨_, Or.inl p.property⟩
abbrev rim (p : exterior L) : scope L := ⟨_, Or.inr p.property⟩

/-- Two adjacent active sites. Each has a cap and an incoming pin.
The first outgoing neighbor is active. The second may be pinned. -/
structure Domino (L : Finset Vertex) where
  p : L
  q : L
  v : L
  z : scope L
  c : exterior L
  d : exterior L
  i : exterior L
  j : exterior L
  pq : p.val ≠ q.val
  hv : v.val ∉ ({p.val,q.val} : Finset Vertex)
  hz : z.val ∉ ({p.val,q.val} : Finset Vertex)
  zv : z.val ≠ v.val
  top : ∀ u : scope L, latticeDistance p.val u.val = 1 ↔
    u = inside q ∨ u = rim c ∨ u = rim i ∨ u = inside v
  bot : ∀ u : scope L, latticeDistance q.val u.val = 1 ↔
    u = inside p ∨ u = rim d ∨ u = rim j ∨ u = z

namespace Domino
variable (D : Domino L)

def block := ({D.p.val,D.q.val} : Finset Vertex)
abbrev rest := L \ D.block
abbrev restrict : D.rest ⊆ L := sdiff_subset
abbrev output : D.rest := ⟨D.v.val, mem_sdiff.mpr ⟨D.v.property,D.hv⟩⟩

def bottom (s : Coloring (exterior L)) (η : Coloring D.rest) :=
  if h : D.z.val ∈ L then η ⟨_,mem_sdiff.mpr ⟨h,D.hz⟩⟩
  else s ⟨_,D.z.property.resolve_left h⟩

lemma inn (s : Coloring (exterior L)) (σ : Coloring L) (p : L) :
    extendColoring s σ (inside p) = σ p := by simp [extendColoring, p.property]

lemma ext (s : Coloring (exterior L)) (σ : Coloring L) (p : exterior L) :
    extendColoring s σ (rim p) = s p := by simp [extendColoring, p.property.1]

lemma out (s : Coloring (exterior L)) (σ : Coloring L) :
    extendColoring s σ D.z = D.bottom s (proj D.restrict σ) := by
  unfold extendColoring bottom
  split <;> rfl

lemma outside (s : Coloring (exterior L)) (σ r : Coloring L)
    (e : proj D.restrict σ = proj D.restrict r) (x : scope L)
    (hx : x.val ∉ D.block) : extendColoring s σ x = extendColoring s r x := by
  unfold extendColoring
  split
  · rename_i h
    exact congrFun e ⟨_,mem_sdiff.mpr ⟨h,hx⟩⟩
  · rfl

lemma test (s : Coloring (exterior L)) (σ r : Coloring L) (hr : r ∈ extensions s)
    (e : proj D.restrict σ = proj D.restrict r) :
    σ ∈ extensions s ↔
      ((σ D.p ∈ (pool (s D.c) (σ D.v)).erase (s D.i) ∧
        σ D.q ∈ (pool (s D.d) (extendColoring s σ D.z)).erase (s D.j)) ∧ σ D.p ≠ σ D.q) := by
  rw [mem_extensions_iff] at hr ⊢
  simp only [pool, mem_erase, mem_univ, and_true]
  constructor
  · intro h
    have top (u : scope L) := fun hu => h (inside D.p) u ((D.top u).mpr hu)
    have bot (u : scope L) := fun hu => h (inside D.q) u ((D.bot u).mpr hu)
    simp only [inn] at top bot
    refine ⟨⟨⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩⟩, ?_⟩
    · simpa only [ext] using top (rim D.i) (Or.inr (Or.inr (Or.inl rfl)))
    · simpa only [inn] using top (inside D.v) (Or.inr (Or.inr (Or.inr rfl)))
    · simpa only [ext] using top (rim D.c) (Or.inr (Or.inl rfl))
    · simpa only [ext] using bot (rim D.j) (Or.inr (Or.inr (Or.inl rfl)))
    · exact bot D.z (Or.inr (Or.inr (Or.inr rfl)))
    · simpa only [ext] using bot (rim D.d) (Or.inr (Or.inl rfl))
    · simpa only [inn] using top (inside D.q) (Or.inl rfl)
  rintro ⟨⟨⟨ai,av,ac⟩,⟨bj,bz,bd⟩⟩,ab⟩
  have near (x y : scope L) (hx : x.val ∈ D.block) (he : latticeDistance x.val y.val = 1) :
      extendColoring s σ x ≠ extendColoring s σ y := by
    simp only [block,mem_insert,mem_singleton] at hx
    rcases hx with hp|hq
    · have eq : x = inside D.p := Subtype.ext hp
      subst x
      rcases (D.top y).mp he with rfl|rfl|rfl|rfl <;> simp only [inn,ext] <;> assumption
    · have eq : x = inside D.q := Subtype.ext hq
      subst x
      rcases (D.bot y).mp he with rfl|rfl|rfl|rfl <;> simp only [inn,ext] <;> first | assumption | exact ab.symm
  intro x y d
  by_cases hx : x.val ∈ D.block
  · exact near x y hx d
  by_cases hy : y.val ∈ D.block
  · exact (near y x hy (rev d)).symm
  rw [D.outside s σ r e x hx, D.outside s σ r e y hy]
  exact hr x y d

lemma count (s : Coloring (exterior L)) (η : Coloring D.rest)
    (hn : (fiber D.restrict s η).Nonempty) :
    (fiber D.restrict s η).card =
      ways (s D.c) (s D.d) (s D.i) (s D.j) (η D.output) (D.bottom s η) := by
  obtain ⟨r,hr⟩ := hn
  obtain ⟨h0,er⟩ := mem_filter.mp hr
  change proj D.restrict r = η at er
  subst η
  unfold ways pairs
  apply card_bij (fun σ _ => (σ D.p, σ D.q))
  · intro σ h
    obtain ⟨hs,he⟩ := mem_filter.mp h
    have m := (D.test s σ r h0 he).mp hs
    rw [D.out] at m
    rw [← he]
    exact mem_filter.mpr ⟨mk_mem_product m.1.1 m.1.2, m.2⟩
  · intro σ h τ k e
    have eq : proj D.restrict σ = proj D.restrict τ :=
      (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
    funext x
    by_cases a : x.val = D.p.val
    · rw [show x = D.p from Subtype.ext a]; exact congrArg Prod.fst e
    by_cases b : x.val = D.q.val
    · rw [show x = D.q from Subtype.ext b]; exact congrArg Prod.snd e
    exact congrFun eq ⟨_,mem_sdiff.mpr ⟨x.property, by simp [block,a,b]⟩⟩
  · rintro ⟨a,b⟩ h
    let σ : Coloring L := fun x =>
      if x.val = D.p.val then a else if x.val = D.q.val then b else r x
    have e : proj D.restrict σ = proj D.restrict r := by
      funext x
      have hx := (mem_sdiff.mp x.property).2
      simp only [block, mem_insert, mem_singleton, not_or] at hx
      simp only [proj, restrict₂, σ, hx.1,hx.2,ite_false]
    have hp : σ D.p = a := by simp [σ]
    have hq : σ D.q = b := by simp only [σ,D.pq.symm, ite_false, ite_true]
    refine ⟨σ,mem_filter.mpr ⟨(D.test s σ r h0 e).mpr ?_,e⟩,by rw [hp,hq]⟩
    rw [hp,hq,D.out,e,show σ D.v = r D.v from congrFun e D.output]
    obtain ⟨hh,ne⟩ := mem_filter.mp h
    exact ⟨mem_product.mp hh,ne⟩

def key (η : Coloring D.rest) : Coloring D.rest :=
  fun x => if x.val = D.v.val then 0 else η x

lemma key_off {a b : Coloring D.rest} (h : D.key b = D.key a)
    (x : D.rest) (hx : x.val ≠ D.v.val) : b x = a x := by
  simpa [key,hx] using congrFun h x

lemma key_diff (a b : Coloring D.rest) (h : D.key b = D.key a) (ne : a ≠ b) :
    a D.output ≠ b D.output := by
  intro e
  apply ne
  funext x
  by_cases hx : x.val = D.v.val
  · rw [show x = D.output from Subtype.ext hx]; exact e
  exact (D.key_off h x hx).symm

lemma key_bot (s : Coloring (exterior L)) (a b : Coloring D.rest) (h : D.key b = D.key a) :
    D.bottom s b = D.bottom s a := by
  unfold bottom
  split
  · exact D.key_off h _ D.zv
  · rfl

/-- Keep the entire suffix except v. The edge to p frees one color slot
which we use to forbid the old color of v. Then refill the two-site block. -/
lemma recolor (s : Coloring (exterior L)) (η : Coloring D.rest)
    (hn : (fiber D.restrict s η).Nonempty) :
    ∃ b, D.key b = D.key η ∧ η ≠ b ∧ (fiber D.restrict s b).Nonempty := by
  classical
  obtain ⟨σ,hσ⟩ := hn
  obtain ⟨hs,e⟩ := mem_filter.mp hσ
  change proj D.restrict σ = η at e
  subst η
  let f (x : Vertex) := if x = D.p.val then σ D.v else
    if h : x ∈ (L : Set Vertex) ∪ exterior L then extendColoring s σ ⟨x,h⟩ else 0
  obtain ⟨a,ha⟩ := spare D.v.val f
  have diff : a ≠ σ D.v := by
    have h := rev ((D.top (inside D.v)).mpr (Or.inr (Or.inr (Or.inr rfl))))
    simpa [f] using ha D.p.val h
  let τ : Coloring L := fun x => if x.val = D.v.val then a else σ x
  have val (x : scope L) : extendColoring s τ x =
      if x.val = D.v.val then a else extendColoring s σ x := by
    by_cases hx : x.val ∈ L
    · simp only [extendColoring,τ,dite_eq_left hx]
    · have ne : x.val ≠ D.v.val := fun e => hx (e.symm ▸ D.v.property)
      simp [extendColoring,hx,ne]
  have ok (x y : scope L) (hx : x.val ∉ D.block) (hy : y.val ∉ D.block)
      (d : latticeDistance x.val y.val = 1) : extendColoring s τ x ≠ extendColoring s τ y := by
    have fresh (u : scope L) (hu : u.val ∉ D.block) (he : latticeDistance D.v.val u.val = 1) :
        a ≠ extendColoring s σ u := by
      have hp : u.val ≠ D.p.val := fun e => hu (by simp [block,e])
      simpa only [f, ite_eq_right hp, dite_eq_left u.property] using ha _ he
    rw [val,val]
    split <;> split
    · rename_i ex ey; simp [ex,ey,latticeDistance] at d
    · rename_i ex _; exact fresh y hy (ex ▸ d)
    · rename_i _ ey; exact (fresh x hx (ey ▸ rev d)).symm
    · exact (mem_extensions_iff ..).mp hs x y d
  have sub : D.block ⊆ L := insert_subset D.p.property (singleton_subset_iff.mpr D.q.property)
  obtain ⟨r,hr,eq⟩ := fill s τ D.block sub ok
  refine ⟨proj D.restrict r, ?_, ?_, ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩⟩
  · funext x
    unfold key
    split
    · rfl
    · rename_i hx
      exact (eq ⟨_,(mem_sdiff.mp x.property).1⟩ (mem_sdiff.mp x.property).2).trans (ite_eq_right hx)
  · intro e
    have er : σ D.v = r D.v := congrFun e D.output
    rw [eq D.v D.hv] at er
    simp [τ] at er
    exact diff er.symm

noncomputable def N (s : Coloring (exterior L)) (η : Coloring D.rest) :=
  (fiber D.restrict s η).card

lemma support (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
    (sh : Shield s t D.block) (a : Coloring D.rest) (h : D.N s a ≠ 0) :
    (fiber D.restrict t a).Nonempty := by
  have sub : D.block ⊆ L := insert_subset D.p.property (singleton_subset_iff.mpr D.q.property)
  have h' := fiber_bound s t ht D.block sub sh a
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, mul_zero] at h'
  exact h (Nat.eq_zero_of_le_zero h')

lemma balance (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (sh : Shield s t D.block)
    (hc : s D.c = t D.c) (hd : s D.d = t D.d) (hz : D.bottom s = D.bottom t) :
    0 ≤ ∑ a, slack (D.N s a) (D.N t a) := by
  have both (a : Coloring D.rest) (h : D.N s a ≠ 0 ∨ D.N t a ≠ 0) :
      (fiber D.restrict s a).Nonempty ∧ (fiber D.restrict t a).Nonempty := by
    rcases h with h|h
    · exact ⟨card_pos.mp (Nat.pos_of_ne_zero h),D.support s t ht sh a h⟩
    · exact ⟨D.support t s hs (fun x y e n => (sh x y e n).symm) a h,card_pos.mp (Nat.pos_of_ne_zero h)⟩
  have counts' (a : Coloring D.rest) (h : D.N s a ≠ 0 ∨ D.N t a ≠ 0) :
      D.N s a = ways (s D.c) (s D.d) (s D.i) (s D.j) (a D.output) (D.bottom s a) ∧
      D.N t a = ways (s D.c) (s D.d) (t D.i) (t D.j) (a D.output) (D.bottom s a) :=
    ⟨D.count s a (both a h).1, by rw [hc,hd,hz]; exact D.count t a (both a h).2⟩
  apply total_slack D.key (D.N s) (D.N t) (s D.c) (s D.d) (s D.i) (s D.j) (t D.i) (t D.j)
    (fun a => a D.output) (D.bottom s) counts' (D.key_bot s) D.key_diff
  intro a h
  obtain ⟨b,e,n,hb⟩ := D.recolor s a (both a h).1
  exact ⟨b,e,n,Or.inl (card_pos.mpr hb).ne'⟩

/-- Contraction for the entire physical suffix, counting each legal assignment once. -/
theorem half_tv (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (sh : Shield s t D.block)
    (hc : s D.c = t D.c) (hd : s D.d = t D.d) (hz : D.bottom s = D.bottom t) :
    marginalTV D.restrict s t ≤ 1/2 := by
  have u := D.balance s t hs ht sh hc hd hz
  have v := D.balance t s ht hs (fun x y e n => (sh x y e n).symm) hc.symm hd.symm hz.symm
  have e := half (fun η => ((fiber D.restrict s η).card : ℝ)) (fun η => ((fiber D.restrict t η).card : ℝ))
    (by rw [counts]; exact Nat.cast_pos.mpr (card_pos.mpr hs))
    (by rw [counts]; exact Nat.cast_pos.mpr (card_pos.mpr ht))
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) u v
  rw [counts,counts] at e
  exact e

end Domino
end PC000657.Strip
#print axioms PC000657.Strip.Domino.half_tv
