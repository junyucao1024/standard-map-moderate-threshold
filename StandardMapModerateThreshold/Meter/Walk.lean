module

public import StandardMapModerateThreshold.Meter.Stop

/-!
# A bound independent of the number of steps
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Meter

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y a r : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

open Ledger Ledger.Policy
variable {p : Policy} {W : ℝ → ℝ} {m n j : ℕ}

structure Book where
  before : Point → ℝ
  top : Point → ℝ
  mid : Point → ℝ

def walk (p : Policy) (k r : ℝ) (W : ℝ → ℝ) : ℕ → Book
  | 0 => ⟨fun _ => p.f, fun _ => p.f, fun _ => p.f⟩
  | n+1 =>
    let a := walk p k r W n
    ⟨a.top,quick p k r W a.top a.mid a.before,slow p k r W a.top a.mid⟩

theorem before_eq (p : Policy) (k r : ℝ) (W : ℝ → ℝ) (n : ℕ) :
    (walk p k r W n).before = (walk p k r W (n-1)).top := by
  cases n <;> rfl

theorem empty (h : p.Rule k W) :
    Loans p k W (fun _ => p.f) (fun _ => p.f) := by
  have he {r : ℝ} (S : Set ℝ) (ws : Window S) (f : ℝ → ℝ) (hr : 0 ≤ r)
      (hp : IntegrableOn f S) (hf : ∀ x, p.f ≤ f x) :
      (∫ _ in S, p.f) ≤ (∫ x in S, f x) + r :=
    (setIntegral_mono_on (integrableOn_const ws.vol) hp ws.op.measurableSet
      (fun x _ => hf x)).trans (le_add_of_nonneg_right hr)
  refine ⟨pay_const h.pos,pay_const h.pos,?_,?_⟩
  · exact fun S ws _ _ => he S ws _ h.rh (h.qpay.int_on ws.vol) (fun _ => (h.qrange _).1)
  exact fun S ws _ hg => he S ws _ h.rd (graph_int ws hg.toGraph h.payD) (fun _ =>
    (h.qrange _).1.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) h.rd)))

theorem loans (h : p.Rule k W) (e : Reserve p r) (n : ℕ) :
    Loans p k W (walk p k r W n).top (walk p k r W n).mid := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact empty h
    | succ n =>
      have he := ih n (by omega)
      have ha := ih (n-1) (by omega)
      rw [walk]
      dsimp only
      rw [before_eq]
      exact ⟨quick_pay h e he ha.first,slow_pay h e he,quick_owes h e he ha,slow_owes h e he⟩

theorem cycles (p : Policy) (k r : ℝ) (W : ℝ → ℝ) (n : ℕ) :
    Cyclic (walk p k r W n).top ∧ Cyclic (walk p k r W n).mid := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    | succ n =>
      have he := ih n (by omega)
      have ha := ih (n-1) (by omega)
      have hh := stop_cycle k r p.j
      have hm := move_cycle (p:=p) (k:=k) (W:=W) he.1 he.2
      have hs : Cyclic (slow p k r W (walk p k r W n).top (walk p k r W n).mid) :=
        fun x y m n => congrArg₂ (· + ·) (hh x y m n) (hm x y m n)
      rw [walk]
      dsimp only
      rw [before_eq]
      exact ⟨fun x y m n => congrArg₂ (· + ·) (stop_cycle k r (2/3) x y m n)
        (congrArg₂ (· + ·) (hm x y m n)
          (congrArg₂ (· + ·) (weak_cycle (p:=p) (k:=k) (W:=W) ha.1 x y m n)
            (settlement_cycle p k r x y m n))),hs⟩

end StandardMapModerateThreshold.Meter
