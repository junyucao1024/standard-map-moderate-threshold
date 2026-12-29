module

public import StandardMapModerateThreshold.Gate.Entrance

/-!
# Words with bounded lengths of high runs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k : ℝ} {h : ℝ → ℝ} {F : Point → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i e : ℕ}
variable {b₀ : Bool}

def first (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) :=
  outH p k W (start k i) + getHigh p k W (outD p k W (start k i)) i

def two (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) := outH p k W F
def three (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) := outH p k W (two p k W F)
def four (p : Policy) (k : ℝ) (W : ℝ → ℝ) (F : Point → ℝ) := outH p k W (three p k W F)

def runs (p : Policy) (k : ℝ) (W : ℝ → ℝ) (b₀ : Bool) (F : Point → ℝ) :=
  if b₀ then F else F + two p k W F + three p k W F + four p k W F

def single (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) (b₀ : Bool) : ℕ → Point → ℝ
  | 0 => 0
  | e+1 => first p k W i + link p k W i (runs p k W b₀ (single p k W i b₀ e))

def batch (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) (b₀ : Bool) (e : ℕ) :=
  runs p k W b₀ (single p k W i b₀ e)

def x₁ (b₀ : Bool) : ℝ := if b₀ then 0.39268 else 0.46354
def y₁ (b₀ : Bool) : ℝ := if b₀ then 1.32073 else 2.15899

theorem first_cost (l : Law p k W) (i : ℕ) : Dual k 0.02 (first p k W i) 0.35599 0.88674 :=
  ((start_high l i).plus ((start_middle l i).exit l i)).enlarge (by norm_num) (by norm_num)

theorem two_cost (l : Law p k W) (h : Dual k 0.02 F 0.46354 2.15899) :
    Dual k 0.02 (two p k W F) 0.48284 0.13224 :=
  (h.H l (by norm_num) (by norm_num)).enlarge (by norm_num) (by norm_num)

theorem three_cost (l : Law p k W) (h : Dual k 0.02 F 0.46354 2.15899) :
    Dual k 0.02 (three p k W F) 0.47903 0.04673 :=
  ((two_cost l h).H l (by norm_num) (by norm_num)).enlarge (by norm_num) (by norm_num)

theorem four_cost (l : Law p k W) (h : Dual k 0.02 F 0.46354 2.15899) :
    Dual k 0.02 (four p k W F) 0.47429 0.04273 :=
  ((three_cost l h).H l (by norm_num) (by norm_num)).enlarge (by norm_num) (by norm_num)

theorem batch_cost (l : Law p k W) (h : Dual k 0.02 F 0.46354 2.15899) :
    Dual k 0.02 (runs p k W false F) 1.8997 2.38069 :=
  (((h.plus (two_cost l h)).plus (three_cost l h)).plus (four_cost l h)).enlarge
    (by norm_num) (by norm_num)

theorem single_cost (l : Law p k W) (i : ℕ) (b₀ : Bool) (e : ℕ) :
    Dual k 0.02 (single p k W i b₀ e) (x₁ b₀) (y₁ b₀) := by
  induction e with
  | zero =>
    exact (dual_zero _ _).enlarge (by cases b₀ <;> norm_num [x₁]) (by cases b₀ <;> norm_num [y₁])
  | succ e ih =>
    cases b₀
    · exact ((first_cost l i).plus ((batch_cost l ih).linked l i)).enlarge
        (by norm_num [x₁,size]) (by norm_num [y₁,size])
    exact ((first_cost l i).plus (ih.linked l i)).enlarge
      (by norm_num [x₁,y₁,size]) (by norm_num [x₁,y₁,size])

end StandardMapModerateThreshold.Runs

/-!
## Endings with no pair and with no run of five
-/

namespace StandardMapModerateThreshold.Runs

open Flow hiding level
open Gate Signal Ledger Ledger.Policy Budget Seam
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k s : ℝ} {h : ℝ → ℝ}
variable {p : Policy} {W : ℝ → ℝ}
variable {i e : ℕ}

def rest (p : Policy) (k : ℝ) (W : ℝ → ℝ) (i : ℕ) : ℕ → Point → ℝ
  | 0 => 0
  | e+1 => stamp k i + p.liftD k W (rest p k W i e)

theorem rest_cost (l : Law p k W) (i : ℕ) (hs : 0 ≤ s) (hu : s ≤ 0.2) (e : ℕ) :
    Test k s (rest p k W i e) 9.58 (0.502*9.58) := by
  induction e generalizing s with
  | zero => exact (test_zero k s).weaken (by norm_num) (by norm_num)
  | succ e ih =>
    have hd := (ih (by norm_num) (le_refl _)).middle l hs hu
    exact ((stamp_test l.large s i).add hd).weaken (by norm_num) (by norm_num)

theorem lone_cost (l : Law p k W) (i e : ℕ) :
    pair (single p k W i true e) (rest p k W i e) ≤ 10.114 := by
  exact ((single_cost l i true e).cap (rest_cost l i (by norm_num) (by norm_num) e)).trans
    (by norm_num [x₁,y₁])

theorem short_cost (l : Law p k W) (i e : ℕ) :
    pair (batch p k W i false e) (rev (single p k W i true e)) ≤ 7.487 := by
  have h := batch_cost l (single_cost l i false e)
  exact (meeting h.bundle (single_cost l i true e).bundle (by norm_num) (by norm_num)).trans
    (by norm_num [x₁,y₁,Seam.angle,Seam.overlap])

end StandardMapModerateThreshold.Runs
