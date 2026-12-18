module
public import TwoRows
@[expose] public section
namespace PC000657.Witness
open Finset Strip
abbrev C := Fin 5
abbrev W := C × C
def V : Finset Vertex := {(0,0),(0,1),(1,0),(1,1)}
def U : Finset Vertex := {(1,0),(1,1)}
def rim : Finset Vertex := {(-1,0),(-1,1),(0,-1),(1,-1),(0,2),(1,2),(2,0),(2,1)}
def area : Finset Vertex := V ∪ rim

lemma outside (v : Vertex) : v ∈ exterior V ↔ v ∈ rim := by
  have adj (x y : Vertex) : latticeDistance x y = 1 ↔ y ∈ neighbors x := by
    refine ⟨nearby,?_⟩
    simp only [neighbors,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl) <;> unfold latticeDistance <;> omega
  have calcRim : (V.biUnion neighbors) \ V = rim := by decide
  rw [← calcRim,mem_sdiff,mem_biUnion]
  change _ ∧ (∃ x ∈ V, latticeDistance x v = 1) ↔ _
  simp only [adj,and_comm]

lemma scope_iff (v : Vertex) : v ∈ (V : Set Vertex) ∪ exterior V ↔ v ∈ area := by
  simp [area,outside]

def rail (flip : Bool) (v : Vertex) : C :=
  if v = (-1,0) then (if flip then 4 else 3) else
  if v = (-1,1) then (if flip then 3 else 4) else
  if v = (1,-1) ∨ v = (2,1) then 1 else
  if v = (1,2) ∨ v = (2,0) then 2 else 0

def pins (flip : Bool) : Coloring (exterior V) := fun v => rail flip v.val

def paint (flip : Bool) (p x : W) (v : Vertex) : C :=
  if v = (0,0) then p.1 else if v = (0,1) then p.2 else
  if v = (1,0) then x.1 else if v = (1,1) then x.2 else rail flip v

def draw (p x : W) : Coloring V := fun v => paint false p x v.val

def readV (σ : Coloring V) : W × W :=
  ((σ ⟨(0,0),by decide⟩,σ ⟨(0,1),by decide⟩),
   (σ ⟨(1,0),by decide⟩,σ ⟨(1,1),by decide⟩))

lemma recover (σ : Coloring V) : draw (readV σ).1 (readV σ).2 = σ := by
  funext v
  obtain ⟨v,hv⟩ := v
  simp only [V,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> rfl

def outputs : Coloring U ≃ W where
  toFun a := (a ⟨(1,0),by decide⟩,a ⟨(1,1),by decide⟩)
  invFun w v := if v.val = (1,0) then w.1 else w.2
  left_inv a := by
    funext v
    obtain ⟨v,hv⟩ := v
    simp only [U,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> rfl
  right_inv _ := rfl

lemma color_eq (f : Bool) (p x : W) (v : scope V) :
    extendColoring (pins f) (draw p x) v = paint f p x v.val := by
  unfold extendColoring
  split
  · rename_i hv
    obtain ⟨v,hv'⟩ := v
    simp only [V,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> rfl
  · rename_i hv
    simp only [V,mem_insert,mem_singleton,not_or] at hv
    simp only [pins,paint,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,ite_false]

def legal (f : Bool) (p x : W) : Prop :=
  p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ (if f then 4 else 3) ∧
  p.2 ≠ (if f then 3 else 4) ∧ p.1 ≠ x.1 ∧ p.2 ≠ x.2 ∧ x.1 ≠ x.2 ∧
  x.1 ≠ 1 ∧ x.1 ≠ 2 ∧ x.2 ≠ 1 ∧ x.2 ≠ 2

instance (f : Bool) (p x : W) : Decidable (legal f p x) := by unfold legal; infer_instance

set_option maxHeartbeats 1500000 in
lemma test (f : Bool) (p x : W) :
    draw p x ∈ extensions (pins f) ↔ legal f p x := by
  have e : draw p x ∈ extensions (pins f) ↔
      ∀ v ∈ area, ∀ w ∈ area, latticeDistance v w = 1 → paint f p x v ≠ paint f p x w := by
    rw [mem_extensions_iff]
    constructor
    · intro h v hv w hw he
      have t := h ⟨v,(scope_iff v).mpr hv⟩ ⟨w,(scope_iff w).mpr hw⟩ he
      rwa [color_eq,color_eq] at t
    · intro h v w he
      rw [color_eq,color_eq]
      exact h _ ((scope_iff _).mp v.property) _ ((scope_iff _).mp w.property) he
  rw [e]
  cases f <;> norm_num [area,V,rim,Finset.forall_mem_union,paint,rail,latticeDistance,legal] <;> grind


lemma sub : U ⊆ V := by decide

def N (f : Bool) (x : W) := #{p : W | legal f p x}

lemma multiplicity (f : Bool) (x : W) :
    (fiber sub (pins f) (outputs.symm x)).card = N f x := by
  have ev (σ : Coloring V) : proj sub σ = outputs.symm x ↔ (readV σ).2 = x :=
    Equiv.eq_symm_apply outputs
  apply card_bij (fun σ _ => (readV σ).1)
  · intro σ h
    obtain ⟨hσ,e⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _, (test ..).mp ?_⟩
    rw [← (ev σ).mp e,recover]
    exact hσ
  · intro σ a τ b e
    have h1 := (ev σ).mp (mem_filter.mp a).2
    have h2 := (ev τ).mp (mem_filter.mp b).2
    exact (recover σ).symm.trans (by rw [e,h1,← h2,recover])
  · intro p hp
    exact ⟨draw p x,mem_filter.mpr ⟨(test ..).mpr (mem_filter.mp hp).2,(ev _).mpr rfl⟩,rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma numbers :
    (∑ x, N false x) = 31 ∧ (∑ x, N true x) = 31 ∧
    (∑ x, ((N false x : ℤ) - N true x).natAbs) = 22 := by
  decide +kernel

lemma total (f : Bool) : (extensions (pins f)).card = 31 := by
  have h := counts sub (pins f)
  rw [← outputs.symm.sum_comp] at h
  simp only [multiplicity,← Nat.cast_sum] at h
  have t : ∑ x, N f x = 31 := by cases f; exact numbers.1; exact numbers.2.1
  rw [t] at h
  exact Nat.cast_injective (R := ℝ) h.symm

theorem attained : marginalTV sub (pins false) (pins true) = 11/31 := by
  unfold marginalTV
  rw [← outputs.symm.sum_comp]
  simp only [mass_eq,multiplicity,total,← sub_div,abs_div,← sum_div]
  have diff : ∑ x, |(N false x : ℝ) - N true x| = 22 := by
    have e := congrArg (Nat.cast : ℕ → ℝ) numbers.2.2
    simpa using e
  rw [diff]
  norm_num

theorem sharp {ρ : ℝ} (h : ColumnBound 2 ρ) : 11/31 ≤ ρ := by
  have hl : ∀ x ∈ V, 0 ≤ col true x := by
    simp [V,col]
  have hb : InBand V 0 2 := by
    norm_num [InBand,V]
  have ne (f : Bool) : (extensions (pins f)).Nonempty := card_pos.mp (by rw [total]; decide)
  have ag (z : exterior V) (hz : 0 ≤ col true z.val) : pins false z = pins true z := by
    simp [col] at hz
    have a : z.val ≠ (-1,0) := by intro e; rw [e] at hz; contradiction
    have b : z.val ≠ (-1,1) := by intro e; rw [e] at hz; contradiction
    simp [pins,rail,a,b]
  have eq : V \ slice V true 0 = U := by decide
  have t := h V true 0 0 hl hb _ _ (ne false) (ne true) ag
  rw [← attained]
  simpa only [eq] using t

end PC000657.Witness
#print axioms PC000657.Witness.attained
#print axioms PC000657.Witness.sharp
