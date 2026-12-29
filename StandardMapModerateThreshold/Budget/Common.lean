module

public import StandardMapModerateThreshold.Budget.First
public import StandardMapModerateThreshold.Budget.Second

/-!
# Uniform budgets for the two choices of score
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Budget

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k t B w q u : ℝ} {f : ℝ → ℝ}

open Ledger Policy

variable {p : Policy} {W : ℝ → ℝ}

structure Common (p : Policy) : Prop where
  valid : p.Valid
  w : p.w = 0.05
  j : p.j = 5.65
  l : p.l = 54
  floor : 1.12 ≤ p.m
  least : 0.953 ≤ p.f
  A : p.A ≤ 2.116
  ratio : p.weakA ≤ 1.7753
  V : p.V ≤ 1.383
  B : p.B ≤ 1.129
  q : p.q ≤ 0.98814
  ω : p.ω ≤ 0.0112
  IW : p.IW ≤ 8.47
  ID : p.ID ≤ 58.37
  rh : p.rh ≤ 0.00475
  rd : p.rd ≤ 0.00124
  gap : 0.00372 ≤ p.gap
  space : 0.0106 ≤ p.space
  spare : 0.00027 ≤ p.spare

theorem commonA : Common planA := by
  constructor
  · exact validA
  all_goals norm_num [planA,Policy.gap,space,spare,tariff,direct,hcharge,rise,shift,head,extraW,
    main,ArcStep.price,ArcStep.amount]

theorem commonB : Common planB := by
  constructor
  · exact validB
  all_goals norm_num [planB,Policy.gap,space,spare,tariff,direct,hcharge,rise,shift,head,extraW,
    main,ArcStep.price,ArcStep.amount]

structure Law (p : Policy) (k : ℝ) (W : ℝ → ℝ) : Prop extends p.Rule k W where
  shared : Common p
  shape : p = planA ∨ (p = planB ∧ W = wtB)
  root : ∀ u ∈ Ioc (0:ℝ) 5.65, √(W u) ≤ boost 1.176 5.65 0.045 u

theorem root_test {m H t : ℝ} (hm : 0 ≤ m) (ht : t ≤ 0.09) (hH : 5.65 ≤ H)
    (hh : boost m H t 5.65 ≤ 1.176^2) (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 5.65) :
    √(boost m H t u) ≤ boost 1.176 5.65 0.045 u := by
  have he : boost m H t u = boost m H t 5.65 * (5.65/u)^t := by
    rw [boost_low hu.1 (hu.2.trans hH),boost_low (by norm_num) hH,
      show H/u = H/5.65*(5.65/u) by ring,mul_rpow
        (div_nonneg (by linarith only [hH]) (by norm_num) : 0 ≤ H/5.65) (by have := hu.1; positivity),mul_assoc]
  have hv : 0 ≤ boost m H t 5.65 := mul_nonneg hm (rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  rw [he,sqrt_mul hv,
    boost_low hu.1 hu.2,sqrt_eq_rpow ((5.65/u)^t),← rpow_mul (by have := hu.1; positivity : 0 ≤ 5.65/u)]
  exact mul_le_mul (sqrt_le_iff.mpr ⟨by norm_num,hh⟩)
    (rpow_le_rpow_of_exponent_le ((one_le_div hu.1).mpr hu.2) (by linarith only [ht]))
    (rpow_nonneg (by have := hu.1; positivity) _) (by norm_num)

theorem lawA (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : Law planA k wtA :=
  ⟨ruleA hk hu,commonA,Or.inl rfl,root_test (by norm_num) (by norm_num) (by norm_num)
    (midA.2.trans (by norm_num))⟩

theorem lawB (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : Law planB k wtB :=
  ⟨ruleB hk hu,commonB,Or.inr ⟨rfl,rfl⟩,root_test (by norm_num) (by norm_num) (by norm_num)
    (midB.2.trans (by norm_num))⟩

end StandardMapModerateThreshold.Budget
