module
public import Domino
@[expose] public section

namespace PC000657.Strip
open Finset Transfer
variable {L S : Finset Vertex}

/-- A single changed incoming edge can remove at most one choice in a fiber. -/
lemma single_count (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
    (sub : S ⊆ L) (sh : Shield s t S) (p : L) (one : S = {p.val})
    (edge : ∀ u v : exterior L, latticeDistance p.val u.val = 1 →
      latticeDistance p.val v.val = 1 → s u ≠ t u → s v ≠ t v → u = v)
    (η : Coloring (L \ S : Finset Vertex)) :
    (fiber sdiff_subset s η).card ≤ 2 * (fiber sdiff_subset t η).card := by
  classical
  let h : L \ S ⊆ L := sdiff_subset
  have force (σ : Coloring L) (hs : σ ∈ fiber h s η) (no : σ ∉ fiber h t η) :
      ∃ u : exterior L, latticeDistance p.val u.val = 1 ∧ s u ≠ t u ∧ σ p = t u := by
    obtain ⟨r,hr⟩ := ht
    rw [mem_extensions_iff] at hr
    obtain ⟨hs0,e⟩ := mem_filter.mp hs
    rw [mem_extensions_iff] at hs0
    by_contra hn
    apply no
    refine mem_filter.mpr ⟨(mem_extensions_iff ..).mpr ?_,e⟩
    have across (x : L) (y : exterior L) (he : latticeDistance x.val y.val = 1) :
        σ x ≠ t y := by
      by_cases eq : s y = t y
      · rw [← eq]
        simpa only [Domino.inn,Domino.ext] using hs0 (inside x) (rim y) he
      have ex : x = p := Subtype.ext (mem_singleton.mp
        (show x.val ∈ ({p.val} : Finset Vertex) from one ▸
          Classical.byContradiction (fun n => eq (sh x y he n))))
      subst x
      exact fun a => hn ⟨y,he,eq,a⟩
    intro x y d
    unfold extendColoring
    split <;> split
    · rename_i a b
      simpa only [extendColoring,dite_eq_left a,dite_eq_left b] using hs0 x y d
    · exact across _ _ d
    · exact (across _ _ (rev d)).symm
    · rename_i a b
      simpa only [extendColoring,dite_eq_right a,dite_eq_right b] using hr x y d
  have small : (fiber h s η \ fiber h t η).card ≤ 1 := by
    apply card_le_one.mpr
    intro σ a τ b
    obtain ⟨ha,hna⟩ := mem_sdiff.mp a
    obtain ⟨hb,hnb⟩ := mem_sdiff.mp b
    obtain ⟨u,du,nu,eu⟩ := force σ ha hna
    obtain ⟨v,dv,nv,ev⟩ := force τ hb hnb
    have eq := edge u v du dv nu nv
    subst v
    funext x
    by_cases xp : x = p
    · subst x; exact eu.trans ev.symm
    have e : proj h σ = proj h τ := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact congrFun e ⟨_,mem_sdiff.mpr ⟨x.property, fun h' =>
      xp (Subtype.ext (mem_singleton.mp (one ▸ h' : x.val ∈ ({p.val} : Finset Vertex))))⟩⟩
  have c := le_card_sdiff (fiber h t η) (fiber h s η)
  have b := fiber_bound s t ht S sub sh η
  change (fiber h s η).card ≤ 5^S.card * (fiber h t η).card at b
  change (fiber h s η).card ≤ 2 * (fiber h t η).card
  by_cases e : (fiber h t η).card = 0
  · rw [e, mul_zero] at b; omega
  omega

def col (o : Bool) (x : Vertex) := if o then x.1 else -x.1
def atCol (o : Bool) (a b : ℤ) : Vertex := (if o then a else -a,b)

@[simp] lemma col_at (o : Bool) (a b : ℤ) : col o (atCol o a b) = a := by
  cases o <;> simp [atCol,col]

lemma col_eq (o : Bool) (z : Vertex) : atCol o (col o z) z.2 = z := by
  cases o <;> simp [atCol,col]

lemma step_col (o : Bool) {x y : Vertex} (h : latticeDistance x y = 1) :
    col o x ≤ col o y + 1 := by
  unfold latticeDistance at h
  cases o <;> simp [col] <;> omega

lemma edge_col (o : Bool) {x y : Vertex} (h : latticeDistance x y = 1)
    (lt : col o y < col o x) : y = atCol o (col o x - 1) x.2 := by
  unfold latticeDistance at h
  cases o <;> simp [col,atCol,Prod.ext_iff] at lt ⊢ <;> omega

def slice (L : Finset Vertex) (o : Bool) (a : ℤ) := L.filter (fun x => col o x = a)

lemma neighbor_grid (o : Bool) (a b t : ℤ) (ht : t = b+1 ∨ t = b-1) (x : Vertex) :
    latticeDistance (atCol o a b) x = 1 ↔
    x = atCol o a t ∨ x = atCol o a (2*b-t) ∨ x = atCol o (a-1) b ∨ x = atCol o (a+1) b := by
  cases o <;> simp [latticeDistance,atCol,Prod.ext_iff] <;> omega

def rows (L : Finset Vertex) (b t : ℤ) := ∀ x ∈ L, x.2 = b ∨ x.2 = t

/-- Local comparison for a vertical pair with one active outgoing site.
The second outgoing site may be either active or pinned. -/
def PairStep (ρ : ℝ) : Prop :=
  ∀ {L : Finset Vertex} (o : Bool) (a b t : ℤ), (t = b+1 ∨ t = b-1) →
    rows L b t → ∀ D : Domino L,
    D.p.val = atCol o a b → D.q.val = atCol o a t →
    D.v.val = atCol o (a+1) b → D.z.val = atCol o (a+1) t →
    D.c.val = atCol o a (2*b-t) → D.d.val = atCol o a (2*t-b) →
    D.i.val = atCol o (a-1) b → D.j.val = atCol o (a-1) t →
    ∀ s u : Coloring (exterior L), (extensions s).Nonempty → (extensions u).Nonempty →
    Shield s u D.block → s D.c = u D.c → s D.d = u D.d → D.bottom s = D.bottom u →
    marginalTV D.restrict s u ≤ ρ

lemma full_column {ρ : ℝ} (step : PairStep ρ) (o : Bool) (a b t : ℤ) (ht : t = b+1 ∨ t = b-1)
    (hl : ∀ x ∈ L, a ≤ col o x) (hr : rows L b t)
    (p : atCol o a b ∈ L) (q : atCol o a t ∈ L) (v : atCol o (a+1) b ∈ L)
    (s u : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (hu : (extensions u).Nonempty) (agree : ∀ z : exterior L, a ≤ col o z.val → s z = u z)
    (sh : Shield s u (slice L o a)) :
    marginalTV (sdiff_subset : L \ slice L o a ⊆ L) s u ≤ ρ := by
  have th : b = t+1 ∨ b = t-1 := by omega
  have cap (x y : ℤ) (h : y = x+1 ∨ y = x-1) (r : rows L x y)
      (hx : atCol o a x ∈ L) : atCol o a (2*x-y) ∈ exterior L := by
    refine ⟨fun hn => ?_, _, hx, (neighbor_grid o a x y h _).mpr (Or.inr (Or.inl rfl))⟩
    have e := r _ hn
    change 2*x-y = x ∨ 2*x-y = y at e
    omega
  have incoming (x : ℤ) (hx : atCol o a x ∈ L) : atCol o (a-1) x ∈ exterior L := by
    refine ⟨fun hn => ?_, _, hx, (neighbor_grid o a x (x+1) (Or.inl rfl) _).mpr
      (Or.inr (Or.inr (Or.inl rfl)))⟩
    have := hl _ hn
    rw [col_at] at this
    omega
  have zo : atCol o (a+1) t ∈ (L : Set Vertex) ∪ exterior L := by
    by_cases h : atCol o (a+1) t ∈ L
    · exact Or.inl h
    exact Or.inr ⟨h, _, q, (neighbor_grid o a t b th _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have ne (x y : ℤ) : atCol o (a+1) x ≠ atCol o a y := by
    intro e
    have := congrArg (col o) e
    simp at this
  let D : Domino L := {
    p := ⟨_,p⟩, q := ⟨_,q⟩, v := ⟨_,v⟩, z := ⟨_,zo⟩
    c := ⟨_,cap b t ht hr p⟩
    d := ⟨_,cap t b th (fun x hx => (hr x hx).symm) q⟩
    i := ⟨_,incoming _ p⟩, j := ⟨_,incoming _ q⟩
    pq := fun e => (show b ≠ t by omega) (congrArg Prod.snd e)
    hv := by simp [ne]
    hz := by simp [ne]
    zv := fun e => (show t ≠ b by omega) (congrArg Prod.snd e)
    top := by intro x; simp only [Subtype.ext_iff]; exact neighbor_grid o a b t ht _
    bot := by intro x; simp only [Subtype.ext_iff]; exact neighbor_grid o a t b th _ }
  have eq : slice L o a = D.block := by
    ext x
    simp only [slice,mem_filter,Domino.block,mem_insert,mem_singleton,D]
    constructor
    · rintro ⟨hx,ha⟩
      have e := col_eq o x
      rw [ha] at e
      rcases hr x hx with h|h
      · exact Or.inl (h ▸ e.symm)
      · exact Or.inr (h ▸ e.symm)
    rintro (rfl|rfl)
    · exact ⟨p,col_at ..⟩
    · exact ⟨q,col_at ..⟩
  have hz : D.bottom s = D.bottom u := by
    funext η
    unfold Domino.bottom
    split
    · rfl
    exact agree _ (by change a ≤ col o (atCol o (a+1) t); rw [col_at]; omega)
  have res := step o a b t ht hr D rfl rfl rfl rfl rfl rfl rfl rfl s u hs hu (eq ▸ sh)
    (agree _ (col_at o a (2*b-t)).ge) (agree _ (col_at o a (2*t-b)).ge) hz
  rw [eq]
  exact res

lemma from_pair {ρ : ℝ} (step : PairStep ρ) (small : (1:ℝ)/3 ≤ ρ) (o : Bool) (a b : ℤ)
    (hl : ∀ x ∈ L, a ≤ col o x) (hr : rows L b (b+1))
    (s u : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (hu : (extensions u).Nonempty) (agree : ∀ z : exterior L, a ≤ col o z.val → s z = u z) :
    marginalTV (sdiff_subset : L \ slice L o a ⊆ L) s u ≤ ρ := by
  let S := slice L o a
  have sub : S ⊆ L := filter_subset ..
  have next (x : Vertex) (hx : x ∈ L \ S) : a+1 ≤ col o x := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    have := hl _ h
    have ne : col o x ≠ a := fun e => h' (mem_filter.mpr ⟨h,e⟩)
    omega
  have sh : Shield s u S := by
    intro x z e n
    have := next _ (mem_sdiff.mpr ⟨x.property,n⟩)
    have := step_col o e
    exact agree _ (by omega)
  by_cases sep : ∀ z : exterior (L \ S), z.val ∉ S
  · have common (z : exterior L) (hz : z.val ∈ exterior (L \ S)) : s z = u z := by
      obtain ⟨_,x,hx,e⟩ := hz
      have := next _ hx
      have := step_col o e
      exact agree _ (by omega)
    have e := cut s u hs sub (subset_refl (L \ S)) ∅ (fun _ => notMem_empty _) common 0
      (fun v w _ _ h => by
        have eq : v = w := funext fun z => h z (sep z)
        simp [eq,marginalTV]) hu
    rw [zero_mul] at e
    exact e.trans (by linarith)
  push Not at sep
  obtain ⟨z,hz⟩ := sep
  obtain ⟨_,x,hx,he⟩ := z.property
  obtain ⟨hzL,ha⟩ := mem_filter.mp hz
  have nx := next _ hx
  have cx := step_col o he
  have ax : col o x = a+1 := by omega
  by_cases two : atCol o a b ∈ L ∧ atCol o a (b+1) ∈ L
  · have e := col_eq o x
    rw [ax] at e
    rcases hr _ (mem_sdiff.mp hx).1 with h|h
    · rw [h] at e
      exact full_column step o a b (b+1) (Or.inl rfl) hl hr two.1 two.2
        (e.symm ▸ (mem_sdiff.mp hx).1) s u hs hu agree sh
    · rw [h] at e
      exact full_column step o a (b+1) b (by omega) hl (fun r v => (hr r v).symm) two.2 two.1
        (e.symm ▸ (mem_sdiff.mp hx).1) s u hs hu agree sh
  let p : L := ⟨_,hzL⟩
  have one : S = {p.val} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hz, ?_⟩
    intro v hv
    obtain ⟨hL,ev⟩ := mem_filter.mp hv
    have coord (r : Vertex) (h : r ∈ L) (e : col o r = a) :
        r = atCol o a b ∨ r = atCol o a (b+1) := by
      have f := col_eq o r
      rw [e] at f
      rcases hr r h with g|g
      · rw [g] at f; exact Or.inl f.symm
      · rw [g] at f; exact Or.inr f.symm
    change v = z.val
    rcases coord v hL ev with eq|eq <;> rcases coord z.val hzL ha with eu|eu <;> grind
  have cmp (s t : Coloring (exterior L)) (ht : (extensions t).Nonempty)
      (shield : Shield s t S) (ag : ∀ z : exterior L, a ≤ col o z.val → s z = t z)
      (η : Coloring (L \ S : Finset Vertex)) :
      ((fiber sdiff_subset s η).card : ℝ) ≤ 2 * (fiber sdiff_subset t η).card := by
    have edge (v w : exterior L) (dv : latticeDistance p.val v.val = 1)
        (dw : latticeDistance p.val w.val = 1) (nv : s v ≠ t v) (nw : s w ≠ t w) : v = w := by
      have ep : col o p.val = a := ha
      have hv := lt_of_not_ge (fun h => nv (ag v h))
      have hw := lt_of_not_ge (fun h => nw (ag w h))
      exact Subtype.ext ((edge_col o dv (by omega)).trans (edge_col o dw (by omega)).symm)
    exact_mod_cast single_count s t ht sub shield p one edge η
  let h : L \ S ⊆ L := sdiff_subset
  have e := ratios (fun η => ((fiber h s η).card : ℝ)) (fun η => ((fiber h u η).card : ℝ))
    (by rw [counts]; exact Nat.cast_pos.mpr (card_pos.mpr hs))
    (by rw [counts]; exact Nat.cast_pos.mpr (card_pos.mpr hu))
    (by norm_num : (1:ℝ)<2) (cmp s u hu sh agree)
    (cmp u s hs (fun i j d n => (sh i j d n).symm) (fun i h => (agree i h).symm))
  rw [counts,counts] at e
  exact e.trans (by norm_num; linarith)

lemma column_bound (o : Bool) (a b : ℤ)
    (hl : ∀ x ∈ L, a ≤ col o x) (hr : rows L b (b+1))
    (s u : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (hu : (extensions u).Nonempty) (agree : ∀ z : exterior L, a ≤ col o z.val → s z = u z) :
    marginalTV (sdiff_subset : L \ slice L o a ⊆ L) s u ≤ 1/2 := by
  refine from_pair ?_ (by norm_num) o a b hl hr s u hs hu agree
  intro V _ _ _ _ _ _ D _ _ _ _ _ _ _ _
  exact D.half_tv

end PC000657.Strip
#print axioms PC000657.Strip.column_bound
