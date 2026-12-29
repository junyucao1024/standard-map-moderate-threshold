module

public import StandardMapModerateThreshold.Glide.Base

/-!
# Powers of the growth base used in the direction estimates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Glide

open Real Finset OAI.StandardMapEntropy Motion

variable {L : ℝ}

theorem Base.earlyA (h : Base L) : pw L (-0.73) ≤ 0.0047 :=
  h.cert 27 37 47 10000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.earlyB (h : Base L) : pw L (-0.23) ≤ 0.185 :=
  h.cert 17 74 37 200 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.lateQ (h : Base L) : pw L (-0.00055) ≤ 0.996 :=
  h.cert 1 1819 249 250 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.gapA (h : Base L) : pw L (-0.001) ≤ 0.993 :=
  h.cert 1 1000 993 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.gapB (h : Base L) : pw L (-0.02992) ≤ 0.803 :=
  h.cert 7 234 803 1000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.gapL (h : Base L) : pw L (-0.833) ≤ 0.0022 :=
  h.cert 229 275 11 5000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.gapR (h : Base L) : pw L (-1.232) ≤ 0.000117 :=
  h.cert 154 125 117 1000000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.gapH (h : Base L) : pw L (-0.356) ≤ 0.074 :=
  h.cert 11 31 37 500 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.headB (h : Base L) : pw L (-1.081) ≤ 0.000355 :=
  h.cert 227 210 71 200000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.endQ (h : Base L) : pw L (-0.9) ≤ 0.00135 :=
  h.cert 9 10 27 20000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

theorem Base.hZero (h : Base L) : pw L (-0.55188) ≤ 0.01734 :=
  h.cert 133 241 867 50000 (by decide) (by decide) (by decide +kernel) (by norm_num) (by norm_num)

end StandardMapModerateThreshold.Glide
