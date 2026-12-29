module

public import StandardMapModerateThreshold.Certificate.StripTables
public import StandardMapModerateThreshold.Certificate.Uniform

/-! The 26 odd and 36 even cells cover the full closed strips. -/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Cert.Uniform

open Packed

private theorem cell1 : Cover odd (-100000) (-40000) := by
  exact single (odd_row (receipt p1_1_total) (receipt p1_2_total) (receipt p1_3_total) (by decide))

private theorem cell2 : Cover odd (-40000) (-10000) := by
  exact single (odd_row (receipt p2_1_total) (receipt p2_2_total) (receipt p2_3_total) (by decide))

private theorem cell3 : Cover odd (-10000) 0 := by
  exact single (odd_row (receipt p3_1_total) (receipt p3_2_total) (receipt p3_3_total) (by decide))

private theorem cell4 : Cover odd 0 2500 := by
  exact single (odd_row (receipt p4_1_total) (receipt p4_2_total) (receipt p4_3_total) (by decide))

private theorem cell5 : Cover odd 2500 5000 := by
  exact single (odd_row (receipt p5_1_total) (receipt p5_2_total) (receipt p5_3_total) (by decide))

private theorem cell6 : Cover odd 5000 7500 := by
  exact single (odd_row (receipt p6_1_total) (receipt p6_2_total) (receipt p6_3_total) (by decide))

private theorem cell7 : Cover odd 7500 10000 := by
  exact single (odd_row (receipt p7_1_total) (receipt p7_2_total) (receipt p7_3_total) (by decide))

private theorem cell8 : Cover odd 10000 12500 := by
  exact single (odd_row (receipt p8_1_total) (receipt p8_2_total) (receipt p8_3_total) (by decide))

private theorem cell9 : Cover odd 12500 15000 := by
  exact single (odd_row (receipt p9_1_total) (receipt p9_2_total) (receipt p9_3_total) (by decide))

private theorem cell10 : Cover odd 15000 17500 := by
  exact single (odd_row (receipt p10_1_total) (receipt p10_2_total) (receipt p10_3_total) (by decide))

private theorem cell11 : Cover odd 17500 20000 := by
  exact single (odd_row (receipt p11_1_total) (receipt p11_2_total) (receipt p11_3_total) (by decide))

private theorem cell12 : Cover odd 20000 22500 := by
  exact single (odd_row (receipt p12_1_total) (receipt p12_2_total) (receipt p12_3_total) (by decide))

private theorem cell13 : Cover odd 22500 25000 := by
  exact single (odd_row (receipt p13_1_total) (receipt p13_2_total) (receipt p13_3_total) (by decide))

private theorem cell14 : Cover odd 25000 30000 := by
  exact single (odd_row (receipt p14_1_total) (receipt p14_2_total) (receipt p14_3_total) (by decide))

private theorem cell15 : Cover odd 30000 35000 := by
  exact single (odd_row (receipt p15_1_total) (receipt p15_2_total) (receipt p15_3_total) (by decide))

private theorem cell16 : Cover odd 35000 40000 := by
  exact single (odd_row (receipt p16_1_total) (receipt p16_2_total) (receipt p16_3_total) (by decide))

private theorem cell17 : Cover odd 40000 45000 := by
  exact single (odd_row (receipt p17_1_total) (receipt p17_2_total) (receipt p17_3_total) (by decide))

private theorem cell18 : Cover odd 45000 50000 := by
  exact single (odd_row (receipt p18_1_total) (receipt p18_2_total) (receipt p18_3_total) (by decide))

private theorem cell19 : Cover odd 50000 55000 := by
  exact single (odd_row (receipt p19_1_total) (receipt p19_2_total) (receipt p19_3_total) (by decide))

private theorem cell20 : Cover odd 55000 60000 := by
  exact single (odd_row (receipt p20_1_total) (receipt p20_2_total) (receipt p20_3_total) (by decide))

private theorem cell21 : Cover odd 60000 70000 := by
  exact single (odd_row (receipt p21_1_total) (receipt p21_2_total) (receipt p21_3_total) (by decide))

private theorem cell22 : Cover odd 70000 80000 := by
  exact single (odd_row (receipt p22_1_total) (receipt p22_2_total) (receipt p22_3_total) (by decide))

private theorem cell23 : Cover odd 80000 100000 := by
  exact single (odd_row (receipt p23_1_total) (receipt p23_2_total) (receipt p23_3_total) (by decide))

private theorem cell24 : Cover odd 100000 125000 := by
  exact single (odd_row (receipt p24_1_total) (receipt p24_2_total) (receipt p24_3_total) (by decide))

private theorem cell25 : Cover odd 125000 150000 := by
  exact single (odd_row (receipt p25_1_total) (receipt p25_2_total) (receipt p25_3_total) (by decide))

private theorem cell26 : Cover odd 150000 200000 := by
  exact single (odd_row (receipt p26_1_total) (receipt p26_2_total) (receipt p26_3_total) (by decide))

theorem odd_cover : Cover odd (-100000) 200000 :=
  join
    (join
      (join
        (join
          cell1
          (join
            cell2
            cell3))
        (join
          cell4
          (join
            cell5
            cell6)))
      (join
        (join
          cell7
          (join
            cell8
            cell9))
        (join
          (join
            cell10
            cell11)
          (join
            cell12
            cell13))))
    (join
      (join
        (join
          cell14
          (join
            cell15
            cell16))
        (join
          cell17
          (join
            cell18
            cell19)))
      (join
        (join
          cell20
          (join
            cell21
            cell22))
        (join
          (join
            cell23
            cell24)
          (join
            cell25
            cell26))))

private theorem cell27 : Cover even (-140000) (-100000) := by
  exact single (even_row
      (twin_row (receipt p27_1_total) (receipt p27_2_total) (by decide))
      (twin_row (receipt p27_3_total) (receipt p27_4_total) (by decide)) (by decide))

private theorem cell28 : Cover even (-100000) (-90000) := by
  exact single (even_row
      (twin_row (receipt p28_1_total) (receipt p28_2_total) (by decide))
      (twin_row (receipt p28_3_total) (receipt p28_4_total) (by decide)) (by decide))

private theorem cell29 : Cover even (-90000) (-85000) := by
  exact single (even_row
      (twin_row (receipt p29_1_total) (receipt p29_2_total) (by decide))
      (twin_row (receipt p29_3_total) (receipt p29_4_total) (by decide)) (by decide))

private theorem cell30 : Cover even (-85000) (-80000) := by
  exact single (even_row
      (twin_row (receipt p30_1_total) (receipt p30_2_total) (by decide))
      (twin_row (receipt p30_3_total) (receipt p30_4_total) (by decide)) (by decide))

private theorem cell31 : Cover even (-80000) (-75000) := by
  exact single (even_row
      (twin_row (receipt p31_1_total) (receipt p31_2_total) (by decide))
      (twin_row (receipt p31_3_total) (receipt p31_4_total) (by decide)) (by decide))

private theorem cell32 : Cover even (-75000) (-70000) := by
  exact single (even_row
      (twin_row (receipt p32_1_total) (receipt p32_2_total) (by decide))
      (twin_row (receipt p32_3_total) (receipt p32_4_total) (by decide)) (by decide))

private theorem cell33 : Cover even (-70000) (-65000) := by
  exact single (even_row
      (twin_row (receipt p33_1_total) (receipt p33_2_total) (by decide))
      (twin_row (receipt p33_3_total) (receipt p33_4_total) (by decide)) (by decide))

private theorem cell34 : Cover even (-65000) (-60000) := by
  exact single (even_row
      (twin_row (receipt p34_1_total) (receipt p34_2_total) (by decide))
      (twin_row (receipt p34_3_total) (receipt p34_4_total) (by decide)) (by decide))

private theorem cell35 : Cover even (-60000) (-50000) := by
  exact single (even_row
      (twin_row (receipt p35_1_total) (receipt p35_2_total) (by decide))
      (twin_row (receipt p35_3_total) (receipt p35_4_total) (by decide)) (by decide))

private theorem cell36 : Cover even (-50000) (-40000) := by
  exact single (even_row
      (twin_row (receipt p36_1_total) (receipt p36_2_total) (by decide))
      (twin_row (receipt p36_3_total) (receipt p36_4_total) (by decide)) (by decide))

private theorem cell37 : Cover even (-40000) (-30000) := by
  exact single (even_row
      (twin_row (receipt p37_1_total) (receipt p37_2_total) (by decide))
      (twin_row (receipt p37_3_total) (receipt p37_4_total) (by decide)) (by decide))

private theorem cell38 : Cover even (-30000) (-20000) := by
  exact single (even_row
      (twin_row (receipt p38_1_total) (receipt p38_2_total) (by decide))
      (twin_row (receipt p38_3_total) (receipt p38_4_total) (by decide)) (by decide))

private theorem cell39 : Cover even (-20000) (-17500) := by
  exact single (even_row
      (twin_row (receipt p39_1_total) (receipt p39_2_total) (by decide))
      (twin_row (receipt p39_3_total) (receipt p39_4_total) (by decide)) (by decide))

private theorem cell40 : Cover even (-17500) (-15000) := by
  exact single (even_row
      (twin_row (receipt p40_1_total) (receipt p40_2_total) (by decide))
      (twin_row (receipt p40_3_total) (receipt p40_4_total) (by decide)) (by decide))

private theorem cell41 : Cover even (-15000) (-12500) := by
  exact single (even_row
      (twin_row (receipt p41_1_total) (receipt p41_2_total) (by decide))
      (twin_row (receipt p41_3_total) (receipt p41_4_total) (by decide)) (by decide))

private theorem cell42 : Cover even (-12500) (-10000) := by
  exact single (even_row
      (twin_row (receipt p42_1_total) (receipt p42_2_total) (by decide))
      (twin_row (receipt p42_3_total) (receipt p42_4_total) (by decide)) (by decide))

private theorem cell43 : Cover even (-10000) (-7500) := by
  exact single (even_row
      (twin_row (receipt p43_1_total) (receipt p43_2_total) (by decide))
      (twin_row (receipt p43_3_total) (receipt p43_4_total) (by decide)) (by decide))

private theorem cell44 : Cover even (-7500) (-5000) := by
  exact single (even_row
      (twin_row (receipt p44_1_total) (receipt p44_2_total) (by decide))
      (twin_row (receipt p44_3_total) (receipt p44_4_total) (by decide)) (by decide))

private theorem cell45 : Cover even (-5000) (-2500) := by
  exact single (even_row
      (twin_row (receipt p45_1_total) (receipt p45_2_total) (by decide))
      (twin_row (receipt p45_3_total) (receipt p45_4_total) (by decide)) (by decide))

private theorem cell46 : Cover even (-2500) 0 := by
  exact single (even_row
      (twin_row (receipt p46_1_total) (receipt p46_2_total) (by decide))
      (twin_row (receipt p46_3_total) (receipt p46_4_total) (by decide)) (by decide))

private theorem cell47 : Cover even 0 2500 := by
  exact single (even_row
      (twin_row (receipt p47_1_total) (receipt p47_2_total) (by decide))
      (twin_row (receipt p47_3_total) (receipt p47_4_total) (by decide)) (by decide))

private theorem cell48 : Cover even 2500 5000 := by
  exact single (even_row
      (twin_row (receipt p48_1_total) (receipt p48_2_total) (by decide))
      (twin_row (receipt p48_3_total) (receipt p48_4_total) (by decide)) (by decide))

private theorem cell49 : Cover even 5000 7500 := by
  exact single (even_row
      (twin_row (receipt p49_1_total) (receipt p49_2_total) (by decide))
      (twin_row (receipt p49_3_total) (receipt p49_4_total) (by decide)) (by decide))

private theorem cell50 : Cover even 7500 10000 := by
  exact single (even_row
      (twin_row (receipt p50_1_total) (receipt p50_2_total) (by decide))
      (twin_row (receipt p50_3_total) (receipt p50_4_total) (by decide)) (by decide))

private theorem cell51 : Cover even 10000 12500 := by
  exact single (even_row
      (twin_row (receipt p51_1_total) (receipt p51_2_total) (by decide))
      (twin_row (receipt p51_3_total) (receipt p51_4_total) (by decide)) (by decide))

private theorem cell52 : Cover even 12500 15000 := by
  exact single (even_row
      (twin_row (receipt p52_1_total) (receipt p52_2_total) (by decide))
      (twin_row (receipt p52_3_total) (receipt p52_4_total) (by decide)) (by decide))

private theorem cell53 : Cover even 15000 17500 := by
  exact single (even_row
      (twin_row (receipt p53_1_total) (receipt p53_2_total) (by decide))
      (twin_row (receipt p53_3_total) (receipt p53_4_total) (by decide)) (by decide))

private theorem cell54 : Cover even 17500 20000 := by
  exact single (even_row
      (twin_row (receipt p54_1_total) (receipt p54_2_total) (by decide))
      (twin_row (receipt p54_3_total) (receipt p54_4_total) (by decide)) (by decide))

private theorem cell55 : Cover even 20000 25000 := by
  exact single (even_row
      (twin_row (receipt p55_1_total) (receipt p55_2_total) (by decide))
      (twin_row (receipt p55_3_total) (receipt p55_4_total) (by decide)) (by decide))

private theorem cell56 : Cover even 25000 30000 := by
  exact single (even_row
      (twin_row (receipt p56_1_total) (receipt p56_2_total) (by decide))
      (twin_row (receipt p56_3_total) (receipt p56_4_total) (by decide)) (by decide))

private theorem cell57 : Cover even 30000 40000 := by
  exact single (even_row
      (twin_row (receipt p57_1_total) (receipt p57_2_total) (by decide))
      (twin_row (receipt p57_3_total) (receipt p57_4_total) (by decide)) (by decide))

private theorem cell58 : Cover even 40000 50000 := by
  exact single (even_row
      (twin_row (receipt p58_1_total) (receipt p58_2_total) (by decide))
      (twin_row (receipt p58_3_total) (receipt p58_4_total) (by decide)) (by decide))

private theorem cell59 : Cover even 50000 60000 := by
  exact single (even_row
      (twin_row (receipt p59_1_total) (receipt p59_2_total) (by decide))
      (twin_row (receipt p59_3_total) (receipt p59_4_total) (by decide)) (by decide))

private theorem cell60 : Cover even 60000 75000 := by
  exact single (even_row
      (twin_row (receipt p60_1_total) (receipt p60_2_total) (by decide))
      (twin_row (receipt p60_3_total) (receipt p60_4_total) (by decide)) (by decide))

private theorem cell61 : Cover even 75000 90000 := by
  exact single (even_row
      (twin_row (receipt p61_1_total) (receipt p61_2_total) (by decide))
      (twin_row (receipt p61_3_total) (receipt p61_4_total) (by decide)) (by decide))

private theorem cell62 : Cover even 90000 160000 := by
  exact single (even_row
      (twin_row (receipt p62_1_total) (receipt p62_2_total) (by decide))
      (twin_row (receipt p62_3_total) (receipt p62_4_total) (by decide)) (by decide))

theorem even_cover : Cover even (-140000) 160000 :=
  join
    (join
      (join
        (join
          (join
            cell27
            cell28)
          (join
            cell29
            cell30))
        (join
          (join
            cell31
            cell32)
          (join
            cell33
            (join
              cell34
              cell35))))
      (join
        (join
          (join
            cell36
            cell37)
          (join
            cell38
            cell39))
        (join
          (join
            cell40
            cell41)
          (join
            cell42
            (join
              cell43
              cell44)))))
    (join
      (join
        (join
          (join
            cell45
            cell46)
          (join
            cell47
            cell48))
        (join
          (join
            cell49
            cell50)
          (join
            cell51
            (join
              cell52
              cell53))))
      (join
        (join
          (join
            cell54
            cell55)
          (join
            cell56
            cell57))
        (join
          (join
            cell58
            cell59)
          (join
            cell60
            (join
              cell61
              cell62)))))

end StandardMapModerateThreshold.Cert.Uniform
