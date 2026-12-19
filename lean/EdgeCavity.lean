module
public import EdgeMass
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex}

def released (p q : Pins L) := configurations p ∪ configurations q

def cavity (p q : Pins L) (v : L) (c : Fin 5) : ℝ :=
  (((released p q).filter (fun σ => σ v = c)).card : ℝ) / (released p q).card

theorem release_pos (p q : Pins L) : (0:ℝ) < (released p q).card := by
  exact_mod_cast card_pos.mpr ((feasible p).mono (subset_union_left (s₂ := configurations q)))

theorem cavity_symm (p q : Pins L) : cavity p q = cavity q p := by
  unfold cavity released
  rw [union_comm]

variable {v : L} {y : exterior L} {p q : Pins L}

theorem released_filter (e : AtEdge v y p q) :
    (released p q).filter (fun σ => ¬ σ v = p v y) = configurations p := by
  ext σ
  rw [mem_filter,released,mem_union]
  constructor
  · rintro ⟨h|h,ne⟩
    · exact h
    exact transfer e σ h ne
  intro h
  exact ⟨.inl h,(show valid p σ from (mem_filter.mp h).2).2 v y e.1⟩

theorem avoid_fraction (e : AtEdge v y p q) :
    1 - cavity p q v (p v y) = (configurations p).card / ((released p q).card : ℝ) := by
  have count := card_filter_add_card_filter_not (s := released p q) (fun σ => σ v = p v y)
  rw [released_filter e] at count
  unfold cavity
  rw [sub_eq_iff_eq_add, add_comm, ← add_div, ← Nat.cast_add,count,div_self (release_pos p q).ne']

theorem cavity_lt (e : AtEdge v y p q) : cavity p q v (p v y) < 1 := by
  apply sub_pos.mp
  rw [avoid_fraction e]
  exact div_pos (by exact_mod_cast card_pos.mpr (feasible p)) (release_pos p q)

theorem cavity_order (e : AtEdge v y p q)
    (order : (configurations p).card ≤ (configurations q).card) :
    cavity p q v (q v y) ≤ cavity p q v (p v y) := by
  have h := avoid_fraction e.flip
  rw [cavity_symm q p,show released q p = released p q from union_comm _ _] at h
  have cmp := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr order)
    (release_pos p q).le
  linarith only [h,avoid_fraction e,cmp]

theorem conditioned (e : AtEdge v y p q) (c : Fin 5) (ne : c ≠ p v y) :
    rootMass p v c = cavity p q v c / (1-cavity p q v (p v y)) := by
  have eq : (configurations p).filter (fun σ => σ v = c) =
      (released p q).filter (fun σ => σ v = c) := by
    rw [← released_filter e]
    ext σ
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ ne⟩,h.2⟩⟩
  rw [avoid_fraction e]
  unfold rootMass cavity
  rw [eq,div_div_div_cancel_right₀ (release_pos p q).ne']

def other (a b : Fin 5) := (univ.erase a).erase b

theorem mismatch (e : AtEdge v y p q) (ne : p v y ≠ q v y) (B : Fin 5 → ℝ) :
    ∑ c ∈ univ.erase (p v y), delta p q v c * B c =
    (cavity p q v (q v y) * B (q v y) +
      (cavity p q v (p v y)-cavity p q v (q v y))/(1-cavity p q v (q v y)) *
        ∑ c ∈ other (p v y) (q v y), cavity p q v c * B c) /
      (1-cavity p q v (p v y)) := by
  have ha := sub_pos.mpr (cavity_lt e)
  have hb := sub_pos.mpr (cavity_lt e.flip)
  rw [cavity_symm q p] at hb
  have zero : rootMass q v (q v y) = 0 := by
    have no (σ : Coloring L) (hs : σ ∈ configurations q) : σ v ≠ q v y :=
      (show valid q σ from (mem_filter.mp hs).2).2 v y e.1
    simp [rootMass,filter_eq_empty_iff.mpr no]
  have first : delta p q v (q v y) = cavity p q v (q v y)/(1-cavity p q v (p v y)) := by
    rw [delta,zero,sub_zero,conditioned e _ ne.symm]
  rw [← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),first,
    add_comm,add_div,div_mul_eq_mul_div]
  congr 1
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro c hc
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hc
  rw [delta,conditioned e _ (mem_erase.mp h₂).1,conditioned e.flip _ h₁,cavity_symm q p]
  field_simp
  ring

theorem cavity_total (p q : Pins L) (v : L) : ∑ c, cavity p q v c = 1 := by
  simp only [cavity, ← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  exact div_self (release_pos p q).ne'

theorem other_mass (p q : Pins L) (v : L) {a b : Fin 5} (ne : a ≠ b) :
    ∑ j ∈ other a b, cavity p q v j = 1-cavity p q v a-cavity p q v b := by
  have h := cavity_total p q v
  rw [← sum_erase_add _ _ (mem_univ a),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)] at h
  unfold other
  linarith only [h]

theorem drop_zero (p q : Pins L) (v : L) (a b : Fin 5) (I : Finset (Fin 5))
    (sub : I ⊆ other a b)
    (support : ∀ j ∈ other a b, j ∉ I → cavity p q v j = 0) (F : Fin 5 → ℝ) :
    (∑ j ∈ other a b, cavity p q v j * F j) =
      ∑ j : I, cavity p q v j.val * F j.val := by
  rw [← sum_subset sub (fun j hj hn => by rw [support j hj hn,zero_mul])]
  exact (sum_attach I (fun j => cavity p q v j * F j)).symm

end
end PC000657.Edge
#print axioms PC000657.Edge.mismatch
#print axioms PC000657.Edge.other_mass
