module
public import EdgeRelabel
@[expose] public section
namespace PC000657.Edge.FixedTable
open Finset
variable {c : CaseKey} {j : Pos c}

theorem rotate_arm (σ : Equiv.Perm (Fin 5)) {n d} {ms} (ok : CodeOK n d ms) :
    ∃ ns, CodeOK n d ns ∧ ∀ a, iarm ns (σ a) = iarm ms a := by
  let r := fun m => maskOf σ (colors m)
  have valid (m) (hm : m ∈ ms.map r) : (colors m).card = 1 ∨ (colors m).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    simpa only [r,mask_size] using (show (colors x).card = 1 ∨ (colors x).card = 2 from ok.2.2.2 x hx)
  have size : ((ms.map r).filter pairBit).length = d := by
    rw [List.filter_map,List.length_map]
    have e : pairBit ∘ r = pairBit := by
      funext m
      apply Bool.eq_iff_iff.mpr
      simp [r,pairBit,mask_size]
    rw [e,ok.2.2.1]
  obtain ⟨ns,hn,hw⟩ := sort_code _ valid
  rw [size,List.length_map,ok.2.1] at hn
  refine ⟨ns,hn,fun a => ?_⟩
  have h : codeWeight ns (σ a) = codeWeight ms a := by
    rw [hw]
    simp only [codeWeight,List.map_map,Function.comp_def,r,unary_mask]
  apply Nat.cast_injective (R := ℝ)
  have cast (xs) (x) : (iarm xs x : ℝ) = codeWeight xs x := by
    simp only [iarm,Nat.cast_list_prod,List.map_map,Function.comp_def,codeWeight,unary]
  rw [cast,cast,h]

theorem rotate (T : FixedTable j) (σ : Equiv.Perm (Fin 5))
    (z : σ 0 = 0) (o : σ 1 = 1) (ban : ∀ a, σ a ∈ missing c.mask ↔ a ∈ missing c.mask) :
    ∃ V, Relabel T V σ := by
  choose ns ok eq using fun i => rotate_arm σ (T.arm i)
  let m := fun i => if T.diag i = 0 then (0 : Fin 32) else maskOf σ (colors (T.diag i))
  have size (i) : (colors (m i)).card = (colors (T.diag i)).card := by
    unfold m
    split
    next h => rw [h]
    exact mask_size _ _
  have absent (i) : m i = 0 ↔ T.diag i = 0 := by
    by_cases h : T.diag i = 0
    · simp [m,h]
    have hi : i ≠ j := by rintro rfl; exact h T.center
    have big : (colors (m i)).card = 3 := by
      rw [size]
      exact ((T.edge i hi).resolve_left (fun e => h e.2)).2
    exact iff_of_false (by intro e; rw [e] at big; exact absurd big (by decide)) h
  have edge (i) (ne : i ≠ j) :
      (c.side i = 0 ∧ m i = 0) ∨ (c.side i = 1 ∧ (colors (m i)).card = 3) := by
    rw [absent,size]
    exact T.edge i ne
  refine ⟨⟨ns,m,ok,(absent j).mpr T.center,edge⟩,z,o,ban,eq,absent,?_⟩
  intro i a
  change σ a ∈ colors (m i) ↔ a ∈ colors (T.diag i)
  by_cases h : T.diag i = 0
  · rw [(absent i).mpr h,h,show colors 0 = ∅ by decide]
    simp
  rw [show m i = _ from ite_eq_right h,colors_mem]

end PC000657.Edge.FixedTable
#print axioms PC000657.Edge.FixedTable.rotate
