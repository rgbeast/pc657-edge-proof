module
public import EdgePins
@[expose] public section
namespace PC000657.Edge
open Finset
noncomputable section
variable {L U : Finset Vertex}

def allowed (p : Pins L) (v : L) (c : Fin 5) :=
  ∀ y : exterior L, latticeDistance v.val y.val = 1 → c ≠ p v y

def after (p : Pins L) (v : L) (c : Fin 5) : Pins (L.erase v.val) :=
  fun i y => if e : y.val = v.val then c else
    p ⟨i.val,mem_of_mem_erase i.property⟩
      ⟨y.val,fun h => y.property.1 (mem_erase.mpr ⟨e,h⟩), by
        obtain ⟨x,hx,hxy⟩ := y.property.2
        exact ⟨x,mem_of_mem_erase hx,hxy⟩⟩

def grow (v : L) (c : Fin 5) (r : Coloring (L.erase v.val)) : Coloring L :=
  fun i => if h : i.val = v.val then c else r ⟨_,mem_erase.mpr ⟨h,i.property⟩⟩

theorem grown (v : L) (c : Fin 5) (r : Coloring (L.erase v.val)) :
    proj (erase_subset v.val L) (grow v c r) = r := by
  funext i
  simp [proj,restrict₂,grow,(mem_erase.mp i.property).1]

theorem remove (p : Pins L) (v : L) (σ : Coloring L) (h : valid p σ) :
    valid (after p v (σ v)) (proj (erase_subset v.val L) σ) := by
  constructor
  · exact fun i j e => h.1 _ _ e
  intro i y e
  unfold after
  split
  · rename_i eq
    rw [eq] at e
    exact h.1 _ v e
  · exact h.2 _ _ e

theorem restore (p : Pins L) (v : L) (c : Fin 5) (hc : allowed p v c)
    (r : Coloring (L.erase v.val)) (hr : valid (after p v c) r) :
    valid p (grow v c r) := by
  have cross (i : L) (hi : i.val ≠ v.val) (e : latticeDistance i.val v.val = 1) :
      r ⟨_,mem_erase.mpr ⟨hi,i.property⟩⟩ ≠ c := by
    have hm := mem_erase.mpr ⟨hi,i.property⟩
    let y : exterior (L.erase v.val) :=
      ⟨v.val,notMem_erase _ _,i.val,hm,e⟩
    simpa [after,y] using hr.2 ⟨_,hm⟩ y e
  constructor
  · intro i j e
    unfold grow
    split <;> split
    · rename_i h k
      simp [h,k,latticeDistance] at e
    · rename_i h k
      rw [h] at e
      exact (cross j k (Strip.rev e)).symm
    · rename_i h k
      rw [k] at e
      exact cross i h e
    · exact hr.1 _ _ e
  intro i y e
  unfold grow
  split
  · rename_i h
    obtain rfl := Subtype.ext h
    exact hc y e
  · rename_i h
    have hm := mem_erase.mpr ⟨h,i.property⟩
    let z : exterior (L.erase v.val) :=
      ⟨y.val, fun hy => y.property.1 (mem_of_mem_erase hy),i.val,hm,e⟩
    have ne : y.val ≠ v.val := fun he => y.property.1 (he.symm ▸ v.property)
    simpa [after,z,ne] using hr.2 ⟨_,hm⟩ z e


/-- Fixing the color at v gives an exact bijection preserving every event
on the remaining vertices, even with inconsistent pins on incident edges. -/
theorem delete_count (p : Pins L) (v : L) (c : Fin 5) (hc : allowed p v c)
    (P : Coloring (L.erase v.val) → Prop) [DecidablePred P] :
    (((configurations p).filter fun σ => σ v = c).filter fun σ =>
      P (proj (erase_subset v.val L) σ)).card =
      ((configurations (after p v c)).filter P).card := by
  classical
  have mem (q : Pins L) (σ : Coloring L) : σ ∈ configurations q ↔ valid q σ := by
    simp [configurations]
  apply card_bij (fun σ _ => proj (erase_subset v.val L) σ)
  · intro σ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hconf,eq⟩ := mem_filter.mp h
    subst c
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,remove p v σ ((mem p σ).mp hconf)⟩,he⟩
  · intro σ hs τ ht eq
    funext i
    by_cases hi : i.val = v.val
    · have e : i = v := Subtype.ext hi
      rw [e]
      exact (mem_filter.mp (mem_filter.mp hs).1).2.trans
        (mem_filter.mp (mem_filter.mp ht).1).2.symm
    exact congrFun eq ⟨_,mem_erase.mpr ⟨hi,i.property⟩⟩
  · intro r hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    refine ⟨grow v c r,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem _ _).mpr
      (restore p v c hc r (mem_filter.mp hr).2),by simp [grow]⟩,?_⟩,grown ..⟩
    rwa [grown]


def rootMass (p : Pins L) (v : L) (c : Fin 5) : ℝ :=
  ((configurations p).filter (fun σ => σ v = c)).card / ((configurations p).card : ℝ)

/-- The actual observation law is the mixture of deleted-region laws.
Zero-probability colors require no choice of conditional distribution. -/
theorem disintegrate (p : Pins L) (v : L) (h : U ⊆ L.erase v.val) (η : Coloring U) :
    law (h.trans (erase_subset v.val L)) p η =
      ∑ c, rootMass p v c * law h (after p v c) η := by
  classical
  let ev (σ : Coloring L) := proj (h.trans (erase_subset v.val L)) σ = η
  have one (c : Fin 5) : rootMass p v c * law h (after p v c) η =
      ((((configurations p).filter ev).filter fun σ => σ v = c).card : ℝ) /
      (configurations p).card := by
    unfold rootMass law
    rw [filter_comm ev]
    by_cases hn : ((configurations p).filter fun σ => σ v = c).Nonempty
    · have hc : allowed p v c := by
        obtain ⟨σ,hs⟩ := hn
        obtain ⟨hconf,eq⟩ := mem_filter.mp hs
        subst c
        exact (show valid p σ from (mem_filter.mp hconf).2).2 v
      have card := delete_count p v c hc (fun _ => True)
      simp only [filter_true] at card
      have eq := delete_count p v c hc (fun r => proj h r = η)
      have pos := card_pos.mpr hn
      rw [card] at pos
      rw [card,div_mul_eq_mul_div,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne'),← eq]
      rfl
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp
  simp only [one,← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  rfl

/-- Deleting the changed vertex erases every difference between the two
pin assignments when both laws expose the same color. -/
theorem after_eq (p q : Pins L) (v : L) (hp : One v.val p q)
    (h : U ⊆ L.erase v.val) (c : Fin 5) :
    law h (after p v c) = law h (after q v c) := by
  apply same
  intro i z e
  unfold after
  split
  · rfl
  · by_contra ne
    obtain ⟨_,_,agree⟩ := hp
    exact (mem_erase.mp i.property).1 (agree _ _ e ne).1

/-- Telescope a change of exposed color, paying once per active neighbor. -/
theorem switchBound (p : Pins L) (v : L) (h : U ⊆ L.erase v.val) (c d : Fin 5)
    (K : ℝ) (bound : ∀ x ∈ L.erase v.val, latticeDistance x v.val = 1 →
      ∀ a b : Pins (L.erase v.val), One x a b → dist (law h a) (law h b) ≤ K) :
    dist (law h (after p v c)) (law h (after p v d)) ≤
      (((L.erase v.val).filter (fun x => latticeDistance x v.val = 1)).card : ℝ)*K := by
  classical
  let M := L.erase v.val
  let T := M.filter (fun x => latticeDistance x v.val = 1)
  let mix (S : Finset Vertex) : Pins M :=
    fun i => if i.val ∈ S then after p v d i else after p v c i
  have start : mix ∅ = after p v c := by funext i; simp [mix]
  have stop : law h (mix T) = law h (after p v d) := by
    apply same
    intro i z e
    unfold mix
    split
    · rfl
    · rename_i hn
      have ne : z.val ≠ v.val := fun eq =>
        hn (mem_filter.mpr ⟨i.property,by rw [← eq]; exact e⟩)
      simp [after,ne]
  have chain (S : Finset Vertex) (sub : S ⊆ T) :
      dist (law h (mix ∅)) (law h (mix S)) ≤ S.card*K := by
    induction S using Finset.induction_on with
    | empty => simp [dist]
    | @insert x S hx ih =>
      obtain ⟨hm,he⟩ := mem_filter.mp (sub (mem_insert_self x S))
      have step : One x (mix S) (mix (insert x S)) := by
        refine ⟨⟨v.val,notMem_erase _ _,x,hm,he⟩,he,?_⟩
        intro i z _ ne
        have eq : i.val = x := by
          by_contra no
          apply ne
          simp [mix,no]
        refine ⟨eq,Subtype.ext ?_⟩
        change z.val = v.val
        by_contra no
        apply ne
        simp [mix,eq,hx,after,no]
      rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (triangle _ (law h (mix S)) _).trans
        (add_le_add (ih ((subset_insert _ _).trans sub)) (bound x hm he _ _ step))
  have result := chain T (Subset.refl _)
  rw [start,stop] at result
  exact result

end
end PC000657.Edge
#print axioms PC000657.Edge.delete_count
#print axioms PC000657.Edge.disintegrate
#print axioms PC000657.Edge.after_eq
#print axioms PC000657.Edge.switchBound
