module

public import StandardMapModerateThreshold.Certificate.OuterTables
public import StandardMapModerateThreshold.Certificate.Uniform

/-! Closed exterior rows, with the nearer absolute coordinate bounded by 24.01. -/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert.Outer

open Packed StandardMapModerateThreshold.Cert.Uniform

def claim (m : Mode) (D : Iv) (n : ℕ) := Paid m D m.X ⟨1,240100⟩ n

def sumPrice (m m' : Mode) (D : Iv) :=
  ∃ a b, claim m D a ∧ claim m' D b ∧ a+b ≤ 23600

theorem sumPrice_mk {m m' : Mode} {D : Iv} {a b : ℕ}
    (p : claim m D a) (q : claim m' D b) (h : a+b ≤ 23600) : sumPrice m m' D :=
  ⟨a,b,p,q,h⟩

private theorem cell21 : Cover (sumPrice .same (.opposite false)) (-5700000) (-3100000) :=
  single (sumPrice_mk (paid_of_total out21_1_total) (paid_of_total out21_2_total) (by decide))

private theorem cell22 : Cover (sumPrice .same (.opposite false)) (-3100000) (-1800000) :=
  single (sumPrice_mk (paid_of_total out22_1_total) (paid_of_total out22_2_total) (by decide))

private theorem cell23 : Cover (sumPrice .same (.opposite false)) (-1800000) (-1200000) :=
  single (sumPrice_mk (paid_of_total out23_1_total) (paid_of_total out23_2_total) (by decide))

private theorem cell24 : Cover (sumPrice .same (.opposite false)) (-1200000) (-900000) :=
  single (sumPrice_mk (paid_of_total out24_1_total) (paid_of_total out24_2_total) (by decide))

private theorem cell25 : Cover (sumPrice .same (.opposite false)) (-900000) (-700000) :=
  single (sumPrice_mk (paid_of_total out25_1_total) (paid_of_total out25_2_total) (by decide))

private theorem cell26 : Cover (sumPrice .same (.opposite false)) (-700000) (-450000) :=
  single (sumPrice_mk (paid_of_total out26_1_total) (paid_of_total out26_2_total) (by decide))

private theorem cell27 : Cover (sumPrice .same (.opposite false)) (-450000) (-280000) :=
  single (sumPrice_mk (paid_of_total out27_1_total) (paid_of_total out27_2_total) (by decide))

private theorem cell28 : Cover (sumPrice .same (.opposite false)) (-280000) (-120000) :=
  single (sumPrice_mk (paid_of_total out28_1_total) (paid_of_total out28_2_total) (by decide))

private theorem cell29 : Cover (sumPrice .same (.opposite false)) (-120000) (-60000) :=
  single (sumPrice_mk (paid_of_total out29_1_total) (paid_of_total out29_2_total) (by decide))

theorem odd_left : Cover (sumPrice .same (.opposite false)) (-5700000) (-60000) :=
  join
    (join
      (join
        cell21
        cell22)
      (join
        cell23
        cell24))
    (join
      (join
        cell25
        cell26)
      (join
        cell27
        (join
          cell28
          cell29)))

private theorem cell30 : Cover (sumPrice .same (.opposite true)) 160000 240000 :=
  single (sumPrice_mk (paid_of_total out30_1_total) (paid_of_total out30_2_total) (by decide))

private theorem cell31 : Cover (sumPrice .same (.opposite true)) 240000 400000 :=
  single (sumPrice_mk (paid_of_total out31_1_total) (paid_of_total out31_2_total) (by decide))

private theorem cell32 : Cover (sumPrice .same (.opposite true)) 400000 620000 :=
  single (sumPrice_mk (paid_of_total out32_1_total) (paid_of_total out32_2_total) (by decide))

private theorem cell33 : Cover (sumPrice .same (.opposite true)) 620000 760000 :=
  single (sumPrice_mk (paid_of_total out33_1_total) (paid_of_total out33_2_total) (by decide))

private theorem cell34 : Cover (sumPrice .same (.opposite true)) 760000 900000 :=
  single (sumPrice_mk (paid_of_total out34_1_total) (paid_of_total out34_2_total) (by decide))

private theorem cell35 : Cover (sumPrice .same (.opposite true)) 900000 1200000 :=
  single (sumPrice_mk (paid_of_total out35_1_total) (paid_of_total out35_2_total) (by decide))

private theorem cell36 : Cover (sumPrice .same (.opposite true)) 1200000 1650000 :=
  single (sumPrice_mk (paid_of_total out36_1_total) (paid_of_total out36_2_total) (by decide))

private theorem cell37 : Cover (sumPrice .same (.opposite true)) 1650000 2400000 :=
  single (sumPrice_mk (paid_of_total out37_1_total) (paid_of_total out37_2_total) (by decide))

private theorem cell38 : Cover (sumPrice .same (.opposite true)) 2400000 3200000 :=
  single (sumPrice_mk (paid_of_total out38_1_total) (paid_of_total out38_2_total) (by decide))

private theorem cell39 : Cover (sumPrice .same (.opposite true)) 3200000 4300000 :=
  single (sumPrice_mk (paid_of_total out39_1_total) (paid_of_total out39_2_total) (by decide))

private theorem cell40 : Cover (sumPrice .same (.opposite true)) 4300000 5700000 :=
  single (sumPrice_mk (paid_of_total out40_1_total) (paid_of_total out40_2_total) (by decide))

theorem odd_right : Cover (sumPrice .same (.opposite true)) 160000 5700000 :=
  join
    (join
      (join
        cell30
        cell31)
      (join
        cell32
        (join
          cell33
          cell34)))
    (join
      (join
        cell35
        (join
          cell36
          cell37))
      (join
        cell38
        (join
          cell39
          cell40)))

private theorem cell1 : Cover (sumPrice (.even true true false) (.even true false false)) (-5700000) (-3100000) :=
  single (sumPrice_mk (paid_of_total out1_1_total) (paid_of_total out1_2_total) (by decide))

private theorem cell2 : Cover (sumPrice (.even true true false) (.even true false false)) (-3100000) (-1800000) :=
  single (sumPrice_mk (paid_of_total out2_1_total) (paid_of_total out2_2_total) (by decide))

private theorem cell3 : Cover (sumPrice (.even true true false) (.even true false false)) (-1800000) (-1200000) :=
  single (sumPrice_mk (paid_of_total out3_1_total) (paid_of_total out3_2_total) (by decide))

private theorem cell4 : Cover (sumPrice (.even true true false) (.even true false false)) (-1200000) (-900000) :=
  single (sumPrice_mk (paid_of_total out4_1_total) (paid_of_total out4_2_total) (by decide))

private theorem cell5 : Cover (sumPrice (.even true true false) (.even true false false)) (-900000) (-700000) :=
  single (sumPrice_mk (paid_of_total out5_1_total) (paid_of_total out5_2_total) (by decide))

private theorem cell6 : Cover (sumPrice (.even true true false) (.even true false false)) (-700000) (-450000) :=
  single (sumPrice_mk (paid_of_total out6_1_total) (paid_of_total out6_2_total) (by decide))

private theorem cell7 : Cover (sumPrice (.even true true false) (.even true false false)) (-450000) (-280000) :=
  single (sumPrice_mk (paid_of_total out7_1_total) (paid_of_total out7_2_total) (by decide))

private theorem cell8 : Cover (sumPrice (.even true true false) (.even true false false)) (-280000) (-120000) :=
  single (sumPrice_mk (paid_of_total out8_1_total) (paid_of_total out8_2_total) (by decide))

private theorem cell9 : Cover (sumPrice (.even true true false) (.even true false false)) (-120000) (-60000) :=
  single (sumPrice_mk (paid_of_total out9_1_total) (paid_of_total out9_2_total) (by decide))

theorem even_left : Cover (sumPrice (.even true true false) (.even true false false)) (-5700000) (-60000) :=
  join
    (join
      (join
        cell1
        cell2)
      (join
        cell3
        cell4))
    (join
      (join
        cell5
        cell6)
      (join
        cell7
        (join
          cell8
          cell9)))

private theorem cell10 : Cover (sumPrice (.even false true false) (.even false false false)) 160000 240000 :=
  single (sumPrice_mk (paid_of_total out10_1_total) (paid_of_total out10_2_total) (by decide))

private theorem cell11 : Cover (sumPrice (.even false true false) (.even false false false)) 240000 400000 :=
  single (sumPrice_mk (paid_of_total out11_1_total) (paid_of_total out11_2_total) (by decide))

private theorem cell12 : Cover (sumPrice (.even false true false) (.even false false false)) 400000 620000 :=
  single (sumPrice_mk (paid_of_total out12_1_total) (paid_of_total out12_2_total) (by decide))

private theorem cell13 : Cover (sumPrice (.even false true false) (.even false false false)) 620000 760000 :=
  single (sumPrice_mk (paid_of_total out13_1_total) (paid_of_total out13_2_total) (by decide))

private theorem cell14 : Cover (sumPrice (.even false true false) (.even false false false)) 760000 900000 :=
  single (sumPrice_mk (paid_of_total out14_1_total) (paid_of_total out14_2_total) (by decide))

private theorem cell15 : Cover (sumPrice (.even false true false) (.even false false false)) 900000 1200000 :=
  single (sumPrice_mk (paid_of_total out15_1_total) (paid_of_total out15_2_total) (by decide))

private theorem cell16 : Cover (sumPrice (.even false true false) (.even false false false)) 1200000 1650000 :=
  single (sumPrice_mk (paid_of_total out16_1_total) (paid_of_total out16_2_total) (by decide))

private theorem cell17 : Cover (sumPrice (.even false true false) (.even false false false)) 1650000 2400000 :=
  single (sumPrice_mk (paid_of_total out17_1_total) (paid_of_total out17_2_total) (by decide))

private theorem cell18 : Cover (sumPrice (.even false true false) (.even false false false)) 2400000 3200000 :=
  single (sumPrice_mk (paid_of_total out18_1_total) (paid_of_total out18_2_total) (by decide))

private theorem cell19 : Cover (sumPrice (.even false true false) (.even false false false)) 3200000 4300000 :=
  single (sumPrice_mk (paid_of_total out19_1_total) (paid_of_total out19_2_total) (by decide))

private theorem cell20 : Cover (sumPrice (.even false true false) (.even false false false)) 4300000 5700000 :=
  single (sumPrice_mk (paid_of_total out20_1_total) (paid_of_total out20_2_total) (by decide))

theorem even_right : Cover (sumPrice (.even false true false) (.even false false false)) 160000 5700000 :=
  join
    (join
      (join
        cell10
        cell11)
      (join
        cell12
        (join
          cell13
          cell14)))
    (join
      (join
        cell15
        (join
          cell16
          cell17))
      (join
        cell18
        (join
          cell19
          cell20)))

end StandardMapModerateThreshold.Cert.Outer
