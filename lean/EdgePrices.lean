module
public import EdgeTables
@[expose] public section
namespace PC000657.Edge
open Finset
open scoped Classical
noncomputable section
variable {L : Finset Vertex} {v : L} {j : Kid v} {p q : Pins L} {A : Minimal v}
  {σ : Equiv.Perm (Fin 5)} {m : ℕ}

namespace ArmTable
variable (T : ArmTable j)

def mass (mask : ℕ) (c : Fin 5) :=
  if c ∉ missing mask then T.count (fun _ a => a ≠ c) else 0

def total (mask : ℕ) := ∑ c, T.mass mask c

def root (mask : ℕ) (c : Fin 5) := T.mass mask c / T.total mask

def step (mask : ℕ) (s : Schedule v) (c : Fin 5) (n : ℕ) (u : ℝ) :=
  let F := s.ban c 0 n
  let G := s.ban c 0 (n+1)
  let Z := T.total mask
  1 - 2*u*Real.sqrt (T.count (fun i a => a ≠ F i.val ∧ a ≠ G i.val) / Z) +
    u^2 * max (T.count (fun i a => a ≠ F i.val) / Z) (T.count (fun i a => a ≠ G i.val) / Z)

def price (mask : ℕ) {o : ℕ} (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (u : ℝ) (c : Fin 5) :=
  ν.E fun k => ∑ n ∈ range (orders k).n,
    (degree (L.erase v.val) ((orders k).site n) : ℝ) * T.step mask (orders k) c n u

def Represents (p : Pins L) (A : Minimal v) (σ : Equiv.Perm (Fin 5)) : Prop :=
  ∀ B : Kid v → Fin 5 → Prop, starSum p A j B = T.count (fun i a => B i (σ.symm a))

variable {T} (rep : T.Represents p A σ) (use : ∀ c, usable p q v c ↔ σ c ∉ missing m)
include rep use

theorem total_eq : starZ p q A j = T.total m := by
  unfold starZ total
  apply Fintype.sum_equiv σ
  intro c
  simp only [mass,use,rep (fun _ a => a ≠ c),Ne,Equiv.symm_apply_eq]

theorem root_eq (star : Star j) (c : Fin 5) : localRoot p q v A c = T.root m (σ c) := by
  rw [localRoot,read_one p q A star,oneBan,total_eq rep use,root,mass]
  simp only [use,rep (fun _ a => a ≠ c),Ne,Equiv.symm_apply_eq]
  split <;> simp

theorem step_eq (star : Star j) (s : Schedule v) (c a : Fin 5) (zero : σ a = 0)
    (n : ℕ) (u : ℝ) : localUpper p q v A s c a n u = T.step m s (σ c) n u := by
  have ban (k : ℕ) (z : Vertex) : σ (s.ban c a k z) = s.ban (σ c) 0 k z := by
    unfold Schedule.ban
    split <;> simp [zero]
  rw [upper_star p q A star,total_eq rep use]
  unfold twoBans oneBan step
  simp only [show ∀ B, starSum p A j B = _ from rep, Ne,Equiv.symm_apply_eq,ban]

theorem price_eq (star : Star j) {o : ℕ} (ν : Mix (Fin o)) (orders : Fin o → Schedule v)
    (c a : Fin 5) (zero : σ a = 0) (u : ℝ) :
    localPrice p q v A ν orders u c a = T.price m ν orders u (σ c) := by
  simp only [localPrice,price,step_eq rep use star _ c a zero]

end ArmTable
end
end PC000657.Edge
