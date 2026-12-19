module
public import EdgeHybridTest
public import EdgeHybridPerm
public import EdgeHybridSymmetry
@[expose] public section
namespace PC000657.Edge.Wing.Layers.Hybrid
open Pool
open Private (M bit)
noncomputable section

theorem ordered_pass {bs : List Panel} (pass : check bs = true)
    {y : ℕ} (hy : y ∈ pool11.values) {a b l r : M}
    (ha : a ∈ Private.triples) (hb : b ∈ Private.triples)
    (hl : l ∈ masks) (hr : r ∈ masks) (o : tag l a ≤ tag r b)
    {p : Panel} (hp : p ∈ bs) : Passed p y l r a b := by
  obtain ⟨τ,h₀,h₁,h₂,h₃⟩ := Private.sort_three (column3 l r a b y)
  let σ := τ.symm
  have z : σ 0 = 0 := τ.symm_apply_eq.mpr h₀.symm
  have u : σ 1 = 1 := τ.symm_apply_eq.mpr h₁.symm
  obtain ⟨v,hv,e⟩ := relabel stable_both.1 hy σ z u
  have col (j) : column3 (ren σ l) (ren σ r) (ren σ a) (ren σ b) v j =
      column3 l r a b y (τ j) := by
    obtain ⟨x,rfl⟩ := σ.surjective j
    have q : τ (σ x) = x := τ.apply_symm_apply _
    simp only [column3,q,e,bit_ren]
  have ord : Private.sorted (column3 (ren σ l) (ren σ r) (ren σ a) (ren σ b) v) = true := by
    exact decide_eq_true (by rw [col,col 2,col 4]; exact ⟨h₂,h₃⟩)
  have tag_eq (s t : M) : tag (ren σ s) (ren σ t) = tag s t := by
    have g (m : M) : bit (ren σ m) 0 = bit m 0 := by simpa only [z] using bit_ren σ m 0
    have f (m : M) : bit (ren σ m) 1 = bit m 1 := by simpa only [u] using bit_ren σ m 1
    simp only [tag,g,f]
  have testrow := row_pass pass ((masks_ren σ r).mpr hr) ((triple_ren σ b).mpr hb) hv
    ((masks_ren σ l).mpr hl) ((triple_ren σ a).mpr ha) (by rw [tag_eq,tag_eq]; exact o) ord hp
  rcases testrow with w|w
  · left
    have ly (m : M) (i) : layer (ren σ m) (σ i) = layer m i :=
      congrArg (fun n => 1 + 3*n) (bit_ren σ m i)
    have eq := (transport σ z u _ _ _ _ a b (ly l) (ly r) ha hb e).verify 170
    exact (congrFun eq p).symm.trans w
  right
  intro x hx t ht fx ft
  obtain ⟨X,hX,ex⟩ := relabel stable_both.2 hx σ z u
  obtain ⟨T,hT,et⟩ := relabel stable_both.2 ht σ z u
  have eq := (transport σ z u _ _ _ _ a b ex et ha hb e).verify 170
  exact (congrFun eq p).symm.trans (w X hX T hT (possible_ren σ ex fx) (possible_ren σ et ft))

theorem tests {bs : List Panel} (pass : check bs = true) {p : Panel} (hp : p ∈ bs) :
    Tests p := by
  intro y hy a ha b hb l hl r hr
  rcases le_total (tag l a) (tag r b) with o|o
  · exact ordered_pass pass hy ha hb hl hr o hp
  rcases ordered_pass pass hy hb ha hr hl o hp with w|w
  · left
    exact (congrFun (swap y (layer l) (layer r) a b 170) p).symm.trans w
  right
  intro x hx z hz fx fz
  exact (congrFun (swap y (unpack x) (unpack z) a b 170) p).symm.trans (w z hz x hx fz fx)

theorem sound {bs : List Panel} (pass : check bs = true) {p : Panel} (hp : p ∈ bs)
    (hm : 0 < p.M) (hn : 0 < p.N) : FixedBound ⟨K 3,170,bs⟩ p :=
  bound hm hn (tests pass hp)

end
end PC000657.Edge.Wing.Layers.Hybrid
#print axioms PC000657.Edge.Wing.Layers.Hybrid.sound
