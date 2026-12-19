module
public import EdgeChildScore
public import EdgePrivateOrder
@[expose] public section
namespace PC000657.Edge.Private.Child
open Finset Cube Cut Fiber
open scoped Classical
noncomputable section

def schedules (c : CaseKey) (F : Counts) (U : Fin 3 → ℕ) (a : Fin 5) :=
  ∑ π : P, ∑ t : Fin 3,
    ((key c).deg (π t) : ℤ) * CountScore.num (c := key c) F π a t.val (U (π t))

theorem schedules_eq (c : CaseKey) (F : Counts) (U : Fin 3 → ℕ) (Z : ℕ) (a : Fin 5)
    (hz : Z = CountScore.total (c := key c) F) :
    schedules c F U a = edges (fun i => charge c F (U i) Z a i) := by
  subst Z
  rw [← edges_eq]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro t _
  have eq : ![stage π t 0,stage π t 1,stage π t 2] = stage π t := by
    funext i
    fin_cases i <;> rfl
  simp only [charge,eq,price,(stages c π a t _).1,(stages c π a t _).2]
  rfl

def verify (c : CaseKey) (F : Counts) (U : Fin 3 → ℕ) :=
  Pair.scoreRow (key c) (CountScore.mass (c := key c) F) (CountScore.total (c := key c) F)
    (ChildScore.bill (c := key c) F U)

theorem stats_eq (d : CaseKey) (w : W) (U : Fin 3 → ℕ) :
    (stats d w U).good = verify d (count w) U := by
  have sz : (50 * (Fintype.card P : ℤ)) = 300 := by decide +kernel
  have e (a : Color) : count w (fun _ x => decide (x ≠ a)) = size w a a a a a a :=
    plain_eq w (fun _ => a)
  have total : sum5 (mass d w) = CountScore.total (c := key d) (count w) := by
    simp only [sum5_eq,mass,CountScore.total,CountScore.mass,e]
  have edge (a : Color) : edges (fun i => price3 d w (U i) (sum5 (mass d w)) a i) =
      schedules d (count w) U a := by
    rw [schedules_eq d (count w) U _ _ total]
    simp only [price_eq]
  simp only [stats,Moments.good_eq,edge,← sz,verify]
  have m : mass d w = CountScore.mass (c := key d) (count w) := by
    funext a
    simp only [mass,CountScore.mass,e]
  rw [total,m]
  rfl

variable {L : Finset Vertex} {v : L} {g : Site v} {p : Pins L}
variable (I : Ix v) (r : Row p (I 0) g)
theorem packed_pass (hg : g ∈ own (I 0)) (σ : Perm) (ok : sorted (code I r σ) = true)
    (h l : ℕ) (U : Fin 3 → ℕ) (bs : List Panel) (pass : check (Key h l) U bs = true) (b : Panel) (hb : b ∈ bs) :
    verify (Key h l) (count (packed I r σ)) U b = true := by
  obtain ⟨hs,ha,hb',hc⟩ := valid_masks I r hg σ
  have all := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pass _ hs) _ ha) _ hb') _ hc
  change (!sorted (code I r σ) || bs.all (stats (Key h l) (packed I r σ) U).good) = true at all
  rw [ok,Bool.not_true,Bool.false_or,stats_eq] at all
  exact List.all_eq_true.mp all b hb

end
end PC000657.Edge.Private.Child
#print axioms PC000657.Edge.Private.Child.packed_pass
