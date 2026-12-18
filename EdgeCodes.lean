module
public import EdgeSum
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L}

theorem five_bits : ∀ f : Fin 5 → Bool, ∃ n : Fin 32, ∀ x, n.val.testBit (Fin.val x) = f x :=
  by decide +kernel

def maskOf (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :=
  Classical.choose (five_bits (fun x => decide (σ.symm x ∈ S)))

def colors (m : Fin 32) := missing m.val

theorem colors_mem (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (x : Fin 5) :
    σ x ∈ colors (maskOf σ S) ↔ x ∈ S := by
  have h := Classical.choose_spec (five_bits (fun a => decide (σ.symm a ∈ S))) (σ x)
  rw [colors,missing,mem_filter,maskOf,h,Equiv.symm_apply_apply,decide_eq_true_eq]
  simp

theorem perm_size (σ : Equiv.Perm (Fin 5)) (S T : Finset (Fin 5))
    (eq : ∀ a, σ a ∈ T ↔ a ∈ S) : T.card = S.card := by
  symm
  apply card_bij (fun a _ => σ a)
  · exact fun a h => (eq a).mpr h
  · exact fun _ _ _ _ h => σ.injective h
  intro b hb
  obtain ⟨a,rfl⟩ := σ.surjective b
  exact ⟨a,(eq a).mp hb,rfl⟩

theorem mask_size (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    (colors (maskOf σ S)).card = S.card := perm_size σ _ _ (colors_mem σ S)

theorem unary_mask (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (x : Fin 5) :
    unary (colors (maskOf σ S)) (σ x) = unary S x := by
  unfold unary
  congr 1
  apply perm_size σ
  intro a
  simp only [mem_sdiff,colors_mem,mem_singleton,EmbeddingLike.apply_eq_iff_eq]

theorem binary_mask (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) (x y : Fin 5) :
    binary (colors (maskOf σ S)) (σ x) (σ y) = binary S x y := by
  unfold binary
  congr 1
  apply perm_size σ
  intro a
  simp only [mem_sdiff,colors_mem,mem_insert,mem_singleton,EmbeddingLike.apply_eq_iff_eq]

def pairBit (m : Fin 32) := decide ((colors m).card = 2)

def CodeOK (n d : ℕ) (ms : List (Fin 32)) : Prop :=
  ms.Pairwise (· ≤ ·) ∧ ms.length = n ∧ (ms.filter pairBit).length = d ∧
    ∀ m ∈ ms, (colors m).card = 1 ∨ (colors m).card = 2

def codeWeight (ms : List (Fin 32)) (x : Fin 5) :=
  (ms.map fun m => unary (colors m) x).prod

theorem sort_code (ms : List (Fin 32)) (h : ∀ m ∈ ms, (colors m).card = 1 ∨ (colors m).card = 2) :
    ∃ ns, CodeOK ms.length (ms.filter pairBit).length ns ∧ ∀ a, codeWeight ns a = codeWeight ms a := by
  let le := fun a b : Fin 32 => decide (a ≤ b)
  have perm := List.mergeSort_perm ms le
  have ord := List.pairwise_mergeSort (le := le)
    (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact le_total) ms
  simp only [le,decide_eq_true_eq] at ord
  exact ⟨_,⟨ord,perm.length_eq,(perm.filter pairBit).length_eq,
    fun m hm => h m (perm.mem_iff.mp hm)⟩,fun a => (perm.map _).prod_eq⟩

theorem arm_code (p : Pins L) (A : Minimal v) (i : Kid v) (σ : Equiv.Perm (Fin 5))
    {s : ℕ} (count : (own i).card + s = branch v i) :
    ∃ ms, CodeOK (3-s) (branch v i-s) ms ∧ ∀ a, codeWeight ms (σ a) = armWeight p A i a := by
  let pins := (bansAt i).toList.map fun z => maskOf σ {pinAt p i z}
  let pairs := (own i).toList.map fun g => maskOf σ (A g).val
  have one (m) (h : m ∈ pins) : (colors m).card = 1 := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rw [mask_size,card_singleton]
  have two (m) (h : m ∈ pairs) : (colors m).card = 2 := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    rw [mask_size,private_list A i g (mem_toList.mp hg)]
  have h (m) (hm : m ∈ pins ++ pairs) : (colors m).card = 1 ∨ (colors m).card = 2 :=
    (List.mem_append.mp hm).imp (one m) (two m)
  obtain ⟨ms,ok,eq⟩ := sort_code _ h
  have no : pins.filter pairBit = [] := List.filter_eq_nil_iff.mpr fun m hm => by
    simp [pairBit,one m hm]
  have yes : pairs.filter pairBit = pairs := List.filter_eq_self.mpr fun m hm => by
    simp [pairBit,two m hm]
  have slots_eq : (bansAt i).card + branch v i = 3 := child_slots i
  have len : (pins ++ pairs).length = 3-s := by
    simp only [pins,pairs,List.length_append,List.length_map,length_toList]
    omega
  have cnt : ((pins ++ pairs).filter pairBit).length = branch v i-s := by
    rw [List.filter_append,no,yes,List.nil_append]
    simp only [pairs,List.length_map,length_toList]
    omega
  rw [len,cnt] at ok
  refine ⟨ms,ok,fun a => ?_⟩
  rw [eq]
  simp only [codeWeight,List.map_append,List.prod_append,pins,pairs,List.map_map,
    Function.comp_def,unary_mask,prod_map_toList,armWeight,pinWeight]

theorem diagonal_code (A : Minimal v) (i j : Kid v) (ne : i ≠ j) (σ : Equiv.Perm (Fin 5)) :
    ∃ m : Fin 32, ((link v i j = 0 ∧ m = 0) ∨ (link v i j = 1 ∧ (colors m).card = 3)) ∧
      ∀ a b, (if m = 0 then 1 else binary (colors m) (σ a) (σ b)) = diagonalWeight A i j a b := by
  rcases diagonal_forms A i j ne with ⟨z,h⟩|⟨e,T,size,h⟩
  · exact ⟨0,Or.inl ⟨z,rfl⟩,fun a b => by simp [h]⟩
  have card := (mask_size σ T).trans size
  have nz : maskOf σ T ≠ 0 := by
    intro eq
    rw [eq] at card
    exact (by decide : (colors 0).card ≠ 3) card
  exact ⟨_,Or.inr ⟨e,card⟩,fun a b => by rw [ite_eq_right nz,binary_mask,h]⟩

end
end PC000657.Edge
#print axioms PC000657.Edge.five_bits
#print axioms PC000657.Edge.arm_code
#print axioms PC000657.Edge.diagonal_code
