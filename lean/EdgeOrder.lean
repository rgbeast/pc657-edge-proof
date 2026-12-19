module
public import EdgeBudget
@[expose] public section
namespace PC000657.Edge
open Finset
noncomputable section
variable {L : Finset Vertex}

/-- An order may repeat a child. Only active neighbors can be listed and
all of them must be covered. No artificial neighbor for the empty case. -/
structure Schedule (v : L) where
  n : ℕ
  site : ℕ → Vertex
  hit : ∀ i < n, site i ∈ L.erase v.val ∧ latticeDistance (site i) v.val = 1
  covers : ∀ x ∈ L.erase v.val, latticeDistance x v.val = 1 → ∃ i < n, site i = x

namespace Schedule
variable {v : L} (s : Schedule v) (p : Pins L) (c b : Fin 5)

def state (j : ℕ) : Pins (L.erase v.val) := by
  classical
  exact fun x => if ∃ i < j, s.site i = x.val then after p v b x else after p v c x

def cost : ℝ :=
  ∑ i ∈ range s.n, loss (s.state p c b i) (s.state p c b (i+1)) *
    degree (L.erase v.val) (s.site i)

theorem route : Route v.val (after p v c) (after p v b) (s.cost p c b) := by
  classical
  refine ⟨s.n,s.state p c b,s.site,?_,?_,?_,le_rfl⟩
  · funext i
    simp [state]
  · intro i z e
    unfold state
    split
    · rfl
    · rename_i hn
      have ne : z.val ≠ v.val := fun eq =>
        hn (s.covers _ i.property (by rw [eq] at e; exact e))
      simp [after,ne]
  intro j hj
  obtain ⟨hm,he⟩ := s.hit j hj
  refine ⟨hm,he,⟨v.val,notMem_erase _ _,s.site j,hm,he⟩,he,?_⟩
  intro i z _ ne
  constructor
  · by_contra no
    have eq : (∃ a < j+1, s.site a = i.val) ↔ ∃ a < j, s.site a = i.val := by
      constructor
      · rintro ⟨a,ha,h⟩
        have na : a ≠ j := by rintro rfl; exact no h.symm
        exact ⟨a,by omega,h⟩
      · rintro ⟨a,ha,h⟩
        exact ⟨a,by omega,h⟩
    apply ne
    simp only [state,eq]
  · apply Subtype.ext
    change z.val = v.val
    by_contra no
    apply ne
    unfold state
    split <;> split <;> simp [after,no]

/-- An order of cost at most the weighted average exists for each
mismatch. The choice can depend on the mismatch. -/
theorem of_average {O : Type} [Fintype O] (ν : Mix O) (orders : O → Schedule v)
    {B : ℝ} (avg : ν.E (fun o => (orders o).cost p c b) ≤ B) :
    Route v.val (after p v c) (after p v b) B := by
  classical
  have ne : (univ : Finset O).Nonempty := by
    by_contra h
    have z := ν.norm
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at z
    norm_num at z
  obtain ⟨o,_,low⟩ := exists_min_image univ (fun i => (orders i).cost p c b) ne
  have cmp := ν.mono (f := fun _ => (orders o).cost p c b)
    (g := fun i => (orders i).cost p c b) (fun i => low i (mem_univ i))
  rw [Mix.const] at cmp
  obtain ⟨n,P,x,a,d,h,t⟩ := (orders o).route p c b
  exact ⟨n,P,x,a,d,h,t.trans (cmp.trans avg)⟩
end Schedule
end
end PC000657.Edge
#print axioms PC000657.Edge.Schedule.of_average
