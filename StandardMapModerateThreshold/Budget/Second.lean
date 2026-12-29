module

public import StandardMapModerateThreshold.Budget.Check

/-!
# Certified clipped logarithmic weight
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Budget

open Flow hiding level
open Real Fine ArcStep Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k t B w q d : ℝ} {S : Set ℝ} {f h : ℝ → ℝ}

open Ledger Policy

def planB : Policy where
  w := 0.05
  j := 5.65
  l := 54
  c := 24
  f := 0.979548
  m := 1.127995
  A := 2.115025
  weakA := 1.7753
  V := 1.382097
  B := 1.127996
  q := 0.987519
  ω := 0.004002
  IW := 8.464942
  ID := 58.354881
  IC := 23.420613
  lo := 0.051004
  hi := 0.051005
  rh := 0.004733
  rd := 0.001196

def wtB := boost 0.979548 259 0.09

theorem validB : planB.Valid := by
  constructor <;> norm_num [planB,direct,hcharge,rise,shift,head,extraW,main,ArcStep.price,ArcStep.amount]

theorem discountB : exp (7.3485*0.09*(-0.031245)) ≤ planB.f := by
  rw [mul_neg]
  exact rebate (by norm_num) (by norm_num [planB]) (by norm_num [planB])

theorem lowB : wtB 0.05 ∈ Icc 2.115024 2.115025 :=
  box 979548 5180 1 2115024 2115025 9 100 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem midB : wtB 5.65 ∈ Icc 1.382096 1.382097 :=
  box 979548 5180 113 1382096 1382097 9 100 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem topB : wtB 54 ∈ Icc 1.127995 1.127996 :=
  box 979548 259 54 1127995 1127996 9 100 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem bendB : wtB 24 ∈ Icc 1.213399 1.213400 :=
  box 979548 259 24 1213399 1213400 9 100 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem interiorB : wtB 0.18 ∈ Icc 1.884725 1.884726 :=
  box 979548 12950 9 1884725 1884726 9 100 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem endcapB : wtB 0.35 ∈ Icc 1.775237 1.775238 :=
  box 979548 740 1 1775237 1775238 9 100 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem capB : WeakCap planB.Wd wtB planB.weakA :=
  weakThree (d:=1.7753) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lowB.2 interiorB.2 (endcapB.2.trans (by norm_num)) (by norm_num) (by norm_num)

theorem ruleB (hk : 1550 ≤ K k) (hu : K k ≤ 10000) : planB.Rule k wtB := by
  refine rule validB (H := 259) (t := 0.09) (by norm_num) (by norm_num [planB])
    hk hu lowB midB topB bendB capB ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [planB]
  intro S hs
  have h := topB.1
  norm_num [wtB] at h
  exact clip_price (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
    (angled hk) hs (by norm_num; linarith only [h]) (by norm_num)

end StandardMapModerateThreshold.Budget
