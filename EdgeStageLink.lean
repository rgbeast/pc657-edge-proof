module
public import EdgeStageScore
@[expose] public section
namespace PC000657.Edge.Timed
open Finset Cube Cut
abbrev Rates := Fin 3 → ℕ → ℕ
def done : Stage → ℕ
  | .done => 1
  | _ => 0

theorem step_index : ∀ (π : P) (t : Fin 3),
    done (stage π t 0) + done (stage π t 1) + done (stage π t 2) = t.val := by
  decide +kernel

def atStep (U : Rates) (g : ℕ → Charge) : Charge :=
  fun i x y z => g (U i (done x + done y + done z)) i x y z

def stats (d : CaseKey) (T : Table d) (U : Rates) :=
  let Z := sum5 (mass (c := d) T)
  let cost := fun a : Color => if a ∉ missing d.mask then
    ((ceilDiv (edges (atStep U (fun u => price3 (c := d) T u Z a))) 300).toNat : ℤ) else 0
  Moments.ofRow (key d) (mass (c := d) T) Z cost

noncomputable section
def schedules (c : CaseKey) (F : Counts) (U : Rates) (a : Fin 5) :=
  ∑ π : P, ∑ t : Fin 3,
    ((key c).deg (π t) : ℤ) * CountScore.num (c := key c) F π a t.val (U (π t) t.val)

theorem schedules_eq (c : CaseKey) (F : Counts) (U : Rates) (Z : ℕ) (a : Fin 5)
    (hz : Z = CountScore.total (c := key c) F) :
    schedules c F U a = edges (atStep U (fun u => charge c F u Z a)) := by
  subst Z
  rw [← edges_eq]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro t _
  have eq : ![stage π t 0,stage π t 1,stage π t 2] = stage π t := by
    funext i
    fin_cases i <;> rfl
  simp only [atStep,step_index,charge,eq,price,(stages c π a t _).1,(stages c π a t _).2]
  rfl

def verify (c : CaseKey) (F : Counts) (U : Rates) :=
  Pair.scoreRow (key c) (CountScore.mass (c := key c) F) (CountScore.total (c := key c) F)
    (StageScore.bill (c := key c) F U)

theorem stats_eq (d : CaseKey) (T : Table d) (U : Rates) :
    (stats d T U).good = verify d T.count U := by
  have sz : (50 * (Fintype.card P : ℤ)) = 300 := by decide +kernel
  have m : mass (c := d) T = CountScore.mass (c := key d) T.count := by
    funext a
    have e := single_eq (c := d) T (fun _ => a)
    simp only [mass,CountScore.mass,e]
  have total : sum5 (mass (c := d) T) = CountScore.total (c := key d) T.count := by
    rw [sum5_eq,m]
    rfl
  have edge (a : Color) : edges (atStep U (fun u =>
      price3 (c := d) T u (sum5 (mass (c := d) T)) a)) = schedules d T.count U a := by
    rw [schedules_eq d T.count U _ _ total]
    simp only [price3_eq]
  simp only [stats,Moments.good_eq,edge,← sz,verify]
  rw [total,m]
  rfl

end
end PC000657.Edge.Timed
#print axioms PC000657.Edge.Timed.stats_eq
