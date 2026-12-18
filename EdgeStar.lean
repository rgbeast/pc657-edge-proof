module
public import EdgeWitness
@[expose] public section
namespace PC000657.Edge
open Finset Strip
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

abbrev Kid (v : L) := ↥(children v)
abbrev Site (v : L) := ↥(grand v)

def touches (i : Kid v) (g : Site v) := i.val ∈ parents v g
def hits (i : Kid v) := univ.filter (touches i)
def common (i j : Kid v) := hits i ∩ hits j
def own (i : Kid v) := univ.filter fun g : Site v => parents v g = {i.val}

theorem hit_iff (i : Kid v) (g : Site v) : g ∈ hits i ↔ i.val ∈ parents v g := by
  simp [hits,touches]

theorem hits_size (i : Kid v) : (hits i).card = branch v i := by
  rw [branch,degree_eq]
  apply card_bij (fun g _ => g.val)
  · exact fun g hg => mem_filter.mpr ⟨g.property,(mem_inter.mp ((hit_iff i g).mp hg)).1⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  exact ⟨⟨x,hx⟩,(hit_iff _ _).mpr (mem_inter.mpr ⟨h,i.property⟩),rfl⟩

theorem common_size (i j : Kid v) : (common i j).card = link v i j := by
  apply card_bij (fun g _ => g.val)
  · intro g hg
    simp only [common,mem_inter,hit_iff,incident] at hg
    exact mem_filter.mpr ⟨g.property,hg⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  refine ⟨⟨x,hx⟩,?_,rfl⟩
  simp only [common,mem_inter,hit_iff,incident]
  exact h

/-- The noncentral children have disjoint sets of incident sites. -/
def Star (j : Kid v) : Prop :=
  ∀ i k : Kid v, i ≠ j → k ≠ j → i ≠ k → Disjoint (hits i) (hits k)

theorem star_single (j : Kid v) (cover : (children v).attach = {j}) : Star j := by
  intro i k ne
  exact (ne (mem_singleton.mp (cover ▸ mem_attach (children v) i))).elim

theorem star_pair (i j : Kid v) (cover : (children v).attach = {i,j}) : Star j := by
  have only (z : Kid v) (h : z ≠ j) : z = i := by
    have a := mem_attach (children v) z
    rw [cover,mem_insert,mem_singleton] at a
    exact a.resolve_right h
  intro a b ha hb ne
  exact (ne ((only a ha).trans (only b hb).symm)).elim

theorem star_triple (i j k : Kid v) (cover : (children v).attach = {i,j,k})
    (opp : shared v i.val k.val = ∅) : Star j := by
  have dis : Disjoint (hits i) (hits k) := by
    rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
    exact (common_size i k).trans (by rw [link,flag,opp,card_empty])
  have only (z : Kid v) (h : z ≠ j) : z = i ∨ z = k := by
    have a := mem_attach (children v) z
    rw [cover,mem_insert,mem_insert,mem_singleton] at a
    exact a.imp_right (fun b => b.resolve_left h)
  intro a b ha hb ne
  rcases only a ha with rfl|rfl <;> rcases only b hb with rfl|rfl
  · exact (ne rfl).elim
  · exact dis
  · exact dis.symm
  · exact (ne rfl).elim

def wings (j : Kid v) := (univ : Finset (Kid v)).erase j

theorem wing_mem (i j : Kid v) : i ∈ wings j ↔ i ≠ j := by simp [wings]

theorem own_iff (i : Kid v) (g : Site v) :
    g ∈ own i ↔ g ∈ hits i ∧ ∀ k : Kid v, g ∈ hits k → k = i := by
  simp only [own,mem_filter,mem_univ,true_and,hit_iff]
  constructor
  · intro h
    rw [h]
    exact ⟨mem_singleton_self _,fun _ e => Subtype.ext (mem_singleton.mp e)⟩
  rintro ⟨hi,only⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr hi)
  intro z hz
  exact mem_singleton.mpr (congrArg Subtype.val (only ⟨z,(mem_inter.mp hz).2⟩ hz))

theorem split_wing {j : Kid v} (star : Star j) (i : Kid v) (ne : i ≠ j) :
    hits i \ hits j = own i := by
  ext g
  rw [mem_sdiff,own_iff]
  refine and_congr_right fun hi => ⟨?_,fun h hj => ne (h j hj).symm⟩
  intro no k hk
  by_contra ki
  have kj : k ≠ j := fun e => no (e ▸ hk)
  exact disjoint_left.mp (star k i kj ne ki) hk hi

theorem wing_count {j : Kid v} (star : Star j) (i : Kid v) (ne : i ≠ j) :
    (own i).card + link v i j = branch v i := by
  rw [← split_wing star i ne,← common_size,← hits_size,common]
  exact card_sdiff_add_card_inter _ _

theorem no_wing (j : Kid v) (g : Site v) :
    g ∈ own j ↔ g ∉ (wings j).biUnion hits := by
  rw [own_iff,mem_biUnion]
  constructor
  · exact fun h ⟨i,hi,hg⟩ => ((wing_mem i j).mp hi) (h.2 i hg)
  intro h
  have only (i : Kid v) (hg : g ∈ hits i) : i = j := by
    by_contra ne
    exact h ⟨i,(wing_mem i j).mpr ne,hg⟩
  obtain ⟨z,hz⟩ := card_pos.mp (arity_pos g)
  let i : Kid v := ⟨z,(mem_inter.mp hz).2⟩
  have mem : g ∈ hits i := (hit_iff _ _).mpr hz
  exact ⟨only i mem ▸ mem,only⟩

theorem hub_count {j : Kid v} (star : Star j) :
    (own j).card + (∑ i ∈ wings j, link v i j) = branch v j := by
  let f := fun i : Kid v => common i j
  have eq : (wings j).biUnion f = hits j \ own j := by
    ext g
    simp only [mem_biUnion,f,common,mem_inter,mem_sdiff,no_wing,not_not]
    constructor
    · exact fun ⟨i,h,u,w⟩ => ⟨w,i,h,u⟩
    · exact fun ⟨w,i,h,u⟩ => ⟨i,h,u,w⟩
  have sub : own j ⊆ hits j := fun g h => ((own_iff j g).mp h).1
  have dis : ((wings j) : Set (Kid v)).PairwiseDisjoint f := by
    intro i hi k hk ne
    exact (star i k ((wing_mem _ _).mp hi) ((wing_mem _ _).mp hk) ne).mono
      inter_subset_left inter_subset_left
  have h := card_biUnion dis
  rw [eq,card_sdiff_of_subset sub] at h
  simp only [f,common_size] at h
  rw [← h,← hits_size]
  have := card_le_card sub
  omega

theorem site_product {j : Kid v} (star : Star j) (F : Site v → ℝ) :
    (∏ g, F g) = (∏ g ∈ own j, F g) * ∏ i ∈ wings j,
      ((∏ g ∈ own i, F g) * ∏ g ∈ common i j, F g) := by
  have dis : ((wings j) : Set (Kid v)).PairwiseDisjoint hits :=
    fun i hi k hk => star i k ((wing_mem _ _).mp hi) ((wing_mem _ _).mp hk)
  have eq : univ \ (wings j).biUnion hits = own j := by
    ext g
    simp [no_wing]
  rw [← prod_sdiff (subset_univ ((wings j).biUnion hits)),eq,prod_biUnion dis]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [← split_wing star i ((wing_mem _ _).mp hi),common]
  have diff : hits i \ hits j = hits i \ (hits i ∩ hits j) := by
    ext; simp
  rw [diff,prod_sdiff inter_subset_left]

end
end PC000657.Edge
#print axioms PC000657.Edge.site_product
#print axioms PC000657.Edge.hub_count
#print axioms PC000657.Edge.wing_count
