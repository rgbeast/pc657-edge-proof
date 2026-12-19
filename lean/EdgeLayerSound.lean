module
public import EdgeLayerSwap
public import EdgeLayerRename
public import EdgeLayerParams
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Pool
open Private (M bit)
noncomputable section

theorem ordered_pass {bs : List Panel} (pass : check bs = true)
    {y : ℕ} (hy : y ∈ pool10.values) {a b l r : M}
    (ha : a ∈ Private.triples) (hb : b ∈ Private.triples)
    (hl : l ∈ masks) (hr : r ∈ masks) (o : tag l a ≤ tag r b)
    {p : Panel} (hp : p ∈ bs) : (make 2 y l r a b).verify 170 p = true := by
  obtain ⟨τ,h₀,h₁,h₂,h₃⟩ := Private.sort_three (column l r a b y)
  let σ := τ.symm
  have z : σ 0 = 0 := τ.symm_apply_eq.mpr h₀.symm
  have u : σ 1 = 1 := τ.symm_apply_eq.mpr h₁.symm
  obtain ⟨v,hv,e⟩ := center_ren hy σ
  have col (j) : column (ren σ l) (ren σ r) (ren σ a) (ren σ b) v j =
      column l r a b y (τ j) := by
    obtain ⟨x,rfl⟩ := σ.surjective j
    have q : τ (σ x) = x := τ.apply_symm_apply _
    simp only [column,q,e,bit_ren]
  have ord : Private.sorted (column (ren σ l) (ren σ r) (ren σ a) (ren σ b) v) = true := by
    exact decide_eq_true (by rw [col,col 2,col 4]; exact ⟨h₂,h₃⟩)
  have tag_eq (s t : M) : tag (ren σ s) (ren σ t) = tag s t := by
    have g (m : M) : bit (ren σ m) 0 = bit m 0 := by simpa only [z] using bit_ren σ m 0
    have f (m : M) : bit (ren σ m) 1 = bit m 1 := by simpa only [u] using bit_ren σ m 1
    simp only [tag,g,f]
  rw [← (change_ren σ z u l r a b ha hb e).verify]
  exact row_pass pass ((masks_ren σ r).mpr hr) ((triple_ren σ b).mpr hb) hv
    ((masks_ren σ l).mpr hl) ((triple_ren σ a).mpr ha) (by rw [tag_eq,tag_eq]; exact o) ord hp

theorem tests {bs : List Panel} (pass : check bs = true) {p : Panel} (hp : p ∈ bs) :
    Tests 2 170 pool10 p := by
  intro y hy a ha b hb l hl r hr
  rcases le_total (tag l a) (tag r b) with o|o
  · exact ordered_pass pass hy ha hb hl hr o hp
  rw [swap y r l b a]
  exact ordered_pass pass hy hb ha hr hl o hp

theorem sound (pass : check Run.bs = true) {p : Panel} (hp : p ∈ Run.bs)
    (hm : 0 < p.M) (hn : 0 < p.N) : FixedBound ⟨K 2,170,Run.bs⟩ p :=
  fixed_bound covers10 hm hn (tests pass hp)

end
end PC000657.Edge.Wing.Layers
#print axioms PC000657.Edge.Wing.Layers.sound
