module
public import Frame
public import Joint
@[expose] public section
namespace PC000657.Strip
open Finset
open Domino

lemma forward (o : Bool) (a x : ℤ) :
    latticeDistance (atCol o a x) (atCol o (a+1) x) = 1 := by
  cases o <;> simp [latticeDistance,atCol]

lemma across (o : Bool) (a x y : ℤ) (h : y = x+1 ∨ y = x-1) :
    latticeDistance (atCol o a x) (atCol o a y) = 1 :=
  (neighbor_grid o a x y h _).mpr (Or.inl rfl)

theorem sharp_pair : PairStep (11/31) := by
  intro L o a b t ht hr D ep eq ev ez ec ed ei ej s u hs hu sh hc hd hz
  have th : b = t+1 ∨ b = t-1 := by omega
  have cap (x y : ℤ) (h : y = x+1 ∨ y = x-1) (r : rows L x y)
      (hx : atCol o (a+1) x ∈ L) : atCol o (a+1) (2*x-y) ∈ exterior L := by
    refine ⟨fun hn => ?_, _, hx, (neighbor_grid o (a+1) x y h _).mpr (Or.inr (Or.inl rfl))⟩
    have e := r _ hn
    change 2*x-y = x ∨ 2*x-y = y at e
    omega
  have top : atCol o (a+1) b ∈ L := ev ▸ D.v.property
  have low (h : D.z.val ∈ L) : atCol o (a+1) t ∈ L := ez ▸ h
  have ne (x y i : ℤ) (hi : i ≤ a+1) : atCol o (a+1+1) x ≠ atCol o i y := by
    intro e
    have := congrArg (col o) e
    rw [col_at,col_at] at this
    omega
  let far (x : ℤ) (h : atCol o (a+1) x ∈ L) : D.FarSite := {
    u := ⟨atCol o (a+1+1) x,by
      by_cases m : atCol o (a+1+1) x ∈ L
      · exact Or.inl m
      exact Or.inr ⟨m,_,h,forward ..⟩⟩
    out := by
      simp only [Domino.block,mem_insert,mem_singleton,ep,eq]
      exact not_or.mpr ⟨ne _ _ _ (by omega),ne _ _ _ (by omega)⟩
    nv := by rw [ev]; exact ne _ _ _ le_rfl
    nz := by rw [ez]; exact ne _ _ _ le_rfl }
  let F : D.Frame := {
    cap := ⟨_,cap b t ht hr top⟩
    l := far b top
    base := fun h => ⟨_, cap t b th (fun v hv => (hr v hv).symm) (low h)⟩
    r := fun h => far t (low h)
    cc := by rw [ec]; exact rev (forward ..)
    dd := by intro h; rw [ed]; exact rev (forward ..)
    lr := fun _ => across o _ _ _ ht
    top := by
      intro y
      simp only [Subtype.ext_iff,inside,rim,ev,ez,ep,far]
      simpa only [show a+1-1 = a by omega] using neighbor_grid o (a+1) b t ht y.val
    bot := by
      intro h y
      simp only [Subtype.ext_iff,inside,rim,ev,ez,eq,far]
      simpa only [show a+1-1 = a by omega] using neighbor_grid o (a+1) t b th y.val }
  have adjacent : latticeDistance D.i.val D.j.val = 1 := by rw [ei,ej]; exact across _ _ _ _ ht
  exact D.physical s u hs hu sh hc hd hz (Frame.properPins s hs _ _ adjacent)
    (Frame.properPins u hu _ _ adjacent) (F.plan s hs)

theorem sharp_column : ColumnBound 2 (11/31) := by
  intro W o a b hl hr
  exact from_pair sharp_pair (by norm_num) o a b hl (fun x hx => by have := hr x hx; omega)

theorem sharp_two_rows {L U : Finset Vertex} (b : ℤ) (h : U ⊆ L) (hu : U.Nonempty)
    (hr : rows L b (b+1)) (s t : Coloring (exterior L)) (hs : (extensions s).Nonempty)
    (ht : (extensions t).Nonempty) (y : exterior L) (ha : AgreeOff s t y.val) :
    marginalTV h s t ≤ min (U.card : ℝ) 2 * (11/31:ℝ)^((distanceTo y.val hu - 3)/2) := by
  rcases le_total (U.card : ℝ) 2 with e | e
  · rw [min_eq_left e]
    exact band_ssm (by norm_num) sharp_column b h hu (old_band hr) s t hs ht y ha
  · rw [min_eq_right e]
    exact joint_band (by norm_num) sharp_column b h hu (old_band hr) s t hs ht y ha

end PC000657.Strip
#print axioms PC000657.Strip.sharp_column
#print axioms PC000657.Strip.sharp_two_rows
