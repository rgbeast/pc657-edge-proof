module
public import EdgeVerify
@[expose] public section
namespace PC000657.Edge

def armAlphabet := (List.finRange 32).filter fun m =>
  decide ((colors m).card = 1 ∨ (colors m).card = 2)

def sortedArms : ℕ → List (List (Fin 32))
  | 0 => [[]]
  | n+1 => (sortedArms n).flatMap fun tail =>
    (armAlphabet.filter fun a => tail.all (fun b => decide (a ≤ b))).map
      (fun a => a :: tail)

def armsAt (n d : ℕ) :=
  (sortedArms n).filter fun ms => decide ((ms.filter pairBit).length = d)

theorem mem_sortedArms (n : ℕ) (ms : List (Fin 32)) :
    ms ∈ sortedArms n ↔ ms.Pairwise (· ≤ ·) ∧ ms.length = n ∧
    ∀ m ∈ ms, (colors m).card = 1 ∨ (colors m).card = 2 := by
  induction n generalizing ms with
  | zero => cases ms <;> simp [sortedArms]
  | succ n ih =>
    cases ms with
    | nil => simp [sortedArms]
    | cons a tail =>
      simp only [sortedArms,List.mem_flatMap,List.mem_map,List.mem_filter,List.cons.injEq,
        armAlphabet,List.mem_finRange,true_and,List.all_eq_true,decide_eq_true_eq,
        List.pairwise_cons,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      constructor
      · rintro ⟨t,ht,b,⟨hb,le⟩,rfl,rfl⟩
        obtain ⟨pw,size,letters⟩ := (ih _).mp ht
        exact ⟨⟨le,pw⟩,size,hb,letters⟩
      rintro ⟨⟨le,pw⟩,size,hb,letters⟩
      exact ⟨tail,(ih _).mpr ⟨pw,size,letters⟩,a,⟨hb,le⟩,rfl,rfl⟩

theorem mem_armsAt (n d : ℕ) (ms : List (Fin 32)) :
    ms ∈ armsAt n d ↔ CodeOK n d ms := by
  simp only [armsAt,List.mem_filter,mem_sortedArms,decide_eq_true_eq,CodeOK]
  tauto

def armChoices (n d : ℕ) : List {ms // CodeOK n d ms} :=
  (armsAt n d).attachWith _ (fun ms h => (mem_armsAt n d ms).mp h)

theorem choices_cover {n d : ℕ} (ms : {ms // CodeOK n d ms}) : ms ∈ armChoices n d :=
  (List.mem_attachWith _ _).mpr ((mem_armsAt n d _).mpr ms.property)

end PC000657.Edge
#print axioms PC000657.Edge.mem_armsAt
