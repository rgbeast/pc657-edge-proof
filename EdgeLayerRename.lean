module
public import EdgeLayerRelabel
public import EdgeLayerRight
public import EdgePrivateOrder
@[expose] public section
namespace PC000657.Edge.Wing.Layers
open Private (M bit)
open Pool Finset
noncomputable section

def ren (σ : Perm) (a : M) := maskOf σ (colors a)

theorem bit_ren (σ : Perm) (a : M) (i : Fin 5) : bit (ren σ a) (σ i) = bit a i := by
  rw [ren,Private.bit_eq]
  simp [bit,colors,missing]

theorem masks_ren (σ : Perm) (a : M) : ren σ a ∈ masks ↔ a ∈ masks := by
  simp only [masks,List.mem_append,Private.pairs_ok,Private.triples_ok,ren,mask_size]

theorem triple_ren (σ : Perm) (a : M) : ren σ a ∈ Private.triples ↔ a ∈ Private.triples := by
  simp only [Private.triples_ok,ren,mask_size]

def center (i : Fin 5) := 69905 - 16^i.val

theorem centers : ∀ i, center i ∈ pool10.values ∧
    ∀ j, unpack (center i) j = if j = i then 0 else 1 := by decide +kernel

theorem center_ren {y : ℕ} (hy : y ∈ pool10.values) (σ : Perm) :
    ∃ v ∈ pool10.values, ∀ i, unpack v (σ i) = unpack y i := by
  have h : pool10.values.all (fun n => (List.finRange 5).any (fun i => center i == n)) = true :=
    by decide +kernel
  obtain ⟨k,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h y hy)
  rw [← eq_of_beq e]
  refine ⟨center (σ k),(centers _).1,fun i => ?_⟩
  simp only [(centers _).2,EmbeddingLike.apply_eq_iff_eq]

theorem change_ren (σ : Perm) (z : σ 0 = 0) (o : σ 1 = 1) (l r a b : M)
    (ha : a ∈ Private.triples) (hb : b ∈ Private.triples)
    {y v : ℕ} (e : ∀ i, unpack v (σ i) = unpack y i) :
    Change (make 2 y l r a b) (make 2 v (ren σ l) (ren σ r) (ren σ a) (ren σ b)) σ := by
  refine ⟨z,o,?_,?_,?_⟩
  · intro i x
    change Fin 3 at i
    fin_cases i
    · exact congrArg (fun n => 1 + 3*n) (bit_ren σ l x)
    · exact e x
    exact congrArg (fun n => 1 + 3*n) (bit_ren σ r x)
  · have nz (m : M) (hm : m ∈ Private.triples) : m ≠ 0 := by
      rintro rfl
      exact absurd hm (by decide)
    intro i
    change Fin 3 at i
    fin_cases i
    · exact iff_of_false (nz _ ((triple_ren σ a).mpr ha)) (nz _ ha)
    · rfl
    exact iff_of_false (nz _ ((triple_ren σ b).mpr hb)) (nz _ hb)
  intro i x
  change Fin 3 at i
  fin_cases i
  · exact colors_mem σ (colors a) x
  · change σ x ∈ colors 0 ↔ x ∈ colors 0
    rw [show colors 0 = ∅ by decide]
    simp
  exact colors_mem σ (colors b) x

end
end PC000657.Edge.Wing.Layers
