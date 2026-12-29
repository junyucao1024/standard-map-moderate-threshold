module

public import StandardMapModerateThreshold.Budget.Check

/-!
# Certified full logarithmic weight
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Budget

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k t B w q d C : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

open Ledger Policy

def planA : Policy where
  w := 0.05
  j := 5.65
  l := 54
  c := 37
  f := 0.953358
  m := 1.127739
  A := 1.599117
  weakA := 1.451
  V := 1.262485
  B := 1.12774
  q := 0.988131
  ω := 0.011192
  IW := 7.4243
  ID := 56.594659
  IC := 37.252235
  lo := 0.031238
  hi := 0.031239
  rh := 0.004049
  rd := 0.001228

def wtA := boost 0.953358 1554 0.05

theorem validA : planA.Valid := by
  constructor <;> norm_num [planA,direct,hcharge,rise,shift,head,extraW,main,ArcStep.price,ArcStep.amount]

theorem discountA : exp (7.3485*0.05*(-0.13)) ≤ planA.f := by
  rw [mul_neg]
  exact rebate (by norm_num) (by norm_num [planA]) (by norm_num [planA])

theorem lowA : wtA 0.05 ∈ Icc 1.599116 1.599117 :=
  box 953358 31080 1 1599116 1599117 1 20 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem midA : wtA 5.65 ∈ Icc 1.262484 1.262485 :=
  box 953358 31080 113 1262484 1262485 1 20 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem topA : wtA 54 ∈ Icc 1.127739 1.12774 :=
  box 953358 259 9 1127739 1127740 1 20 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem bendA : wtA 37 ∈ Icc 1.14926 1.149261 :=
  box 953358 42 1 1149260 1149261 1 20 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem halfA : wtA 777 ∈ Icc 0.986978 0.986979 :=
  box 953358 2 1 986978 986979 1 20 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem interiorA : wtA 0.18 ∈ Icc 1.499909 1.499910 :=
  box 953358 25900 3 1499909 1499910 1 20 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem endcapA : wtA 0.35 ∈ Icc 1.450858 1.450859 :=
  box 953358 4440 1 1450858 1450859 1 20 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem capA : WeakCap planA.Wd wtA planA.weakA :=
  weakThree (d:=1.451) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lowA.2 interiorA.2 (endcapA.2.trans (by norm_num)) (by norm_num) (by norm_num)

theorem ruleA (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : planA.Rule k wtA := by
  refine rule validA (H := 1554) (t := 0.05) (by norm_num) (by norm_num [planA])
    hk hu lowA midA topA bendA capA ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [planA]
  intro S hs
  have hh := halfA
  have hl := topA
  norm_num [wtA] at hh hl
  refine long_price (B := 1.12774) (C := 0.048505) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hk (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ hs
  all_goals norm_num; linarith only [hh.1,hh.2,hl.1,hl.2,log_two_gt_d9]

end StandardMapModerateThreshold.Budget
