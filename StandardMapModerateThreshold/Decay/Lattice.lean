module

public import StandardMapModerateThreshold.Decay.Tail

/-!
# A geometric bound for two-sided increments
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Decay

open Real MeasureTheory Filter Set Flow
open scoped Topology ENNReal

variable {a b t x y s h q r d w : ℝ} {Z : ℝ → ℝ}

/-- It is enough to control excess at integer multiples of the positive
increment. At zero, the lower neighbouring threshold has integral
at most (1+h) times the length of the interval. -/
def lattice (h q t r : ℝ) := ∃ n : ℕ, t = n*h ∧ r = q^n

theorem origin (h q : ℝ) : lattice h q 0 1 := ⟨0,by simp,by simp⟩

theorem lattice.nn (ht : lattice h q t r) (hh : 0 < h) (hq : 0 < q) :
    0 ≤ t ∧ 0 ≤ r := by
  obtain ⟨n,rfl,rfl⟩ := ht
  constructor <;> positivity

theorem lattice.up (ht : lattice h q t r) : lattice h q (t+h) (r*q) := by
  obtain ⟨n,rfl,rfl⟩ := ht
  exact ⟨n+1,by rw [Nat.cast_succ,add_mul,one_mul],(pow_succ _ _).symm⟩

theorem lattice.down (ht : lattice h q t r) (hh : 0 ≤ h) (hq : q*(1+h) = 1)
    (hp : Tail (lattice h q) Z a b (b-a)) (hz : Pay Z) (hab : a ≤ b) :
    (∫ x in Ico a b, cut Z (t-h) x) ≤ (b-a)*(r*(1+h)) := by
  obtain ⟨_|n,rfl,rfl⟩ := ht
  · simp only [Nat.cast_zero,zero_mul,zero_sub,pow_zero,one_mul]
    have he : cut Z (-h) = fun x => Z x + h := by
      ext x; rw [cut,sub_neg_eq_add,max_eq_right (add_nonneg (hz.nn x) hh)]
    rw [he,integral_add (hz.int_on measure_Ico_lt_top.ne)
      (integrableOn_const measure_Ico_lt_top.ne),setIntegral_const,
      volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_add,mul_one]
    exact add_le_add (hp.mean hz (origin _ _)) le_rfl
  rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right,pow_succ,mul_assoc,hq,mul_one]
  exact hp ⟨n,rfl,rfl⟩

private theorem chord (hz : Pay Z) (hs : 0 ≤ s) (hu : s ≤ 1)
    {t₀ t₁ R₀ R₁ : ℝ}
    (h₀ : (∫ x in Ico a b, cut Z t₀ x) ≤ (b-a)*(r*R₀))
    (h₁ : (∫ x in Ico a b, cut Z t₁ x) ≤ (b-a)*(r*R₁)) :
    (∫ x in Ico a b, cut Z ((1-s)*t₀+s*t₁) x) ≤
      ((b-a)*((1-s)*R₀+s*R₁))*r := by
  have i₀ := (cut_pay hz t₀).int_on (μ:=volume) (S:=Ico a b) measure_Ico_lt_top.ne
  have i₁ := (cut_pay hz t₁).int_on (μ:=volume) (S:=Ico a b) measure_Ico_lt_top.ne
  have hv := sub_nonneg.mpr hu
  calc
    _ ≤ ∫ x in Ico a b, (1-s)*cut Z t₀ x + s*cut Z t₁ x := by
      apply integral_mono ((cut_pay hz _).int_on measure_Ico_lt_top.ne)
        ((i₀.const_mul _).add (i₁.const_mul _))
      intro x
      refine max_le (add_nonneg (mul_nonneg hv ((cut_pay hz _).nn _))
        (mul_nonneg hs ((cut_pay hz _).nn _))) ?_
      rw [show Z x - ((1-s)*t₀+s*t₁) = (1-s)*(Z x-t₀)+s*(Z x-t₁) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hv)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hs)
    _ ≤ (1-s)*((b-a)*(r*R₀))+s*((b-a)*(r*R₁)) := by
      rw [integral_add (i₀.const_mul _) (i₁.const_mul _),integral_const_mul,integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ hv) (mul_le_mul_of_nonneg_left h₁ hs)
    _ = _ := by ring

/-- This quote covers every increment below the two affine lines. -/
def bid (h q w y : ℝ) := 1-q*h ≤ y ∧ w ≤ h ∧ 1+w ≤ y ∧ 1+q*w ≤ y

private theorem largest (hh : 0 < h) (hq : 0 < q) (hq₁ : q ≤ 1) (h₀ : bid h q w y) :
    ∃ d ∈ Icc (-h) h, bid h q d y ∧ ∀ u, bid h q u y → u ≤ d := by
  let d := min h (min (y-1) ((y-1)/q))
  have hd : -h ≤ d := by
    have hl : -h ≤ y-1 := by linarith only [h₀.1,mul_le_of_le_one_left hh.le hq₁]
    refine le_min (by linarith only [hh]) (le_min hl ?_)
    rw [le_div_iff₀ hq]
    linarith only [h₀.1]
  have hu : d ≤ min (y-1) ((y-1)/q) := min_le_right ..
  have ht := (le_div_iff₀ hq).mp (hu.trans (min_le_right ..))
  refine ⟨d,⟨hd,min_le_left ..⟩,⟨h₀.1,min_le_left ..,?_,?_⟩,?_⟩
  · exact le_sub_iff_add_le'.mp (hu.trans (min_le_left ..))
  · linarith only [ht]
  intro u hu
  exact le_min hu.2.1 (le_min (le_sub_iff_add_le'.mpr hu.2.2.1)
    ((le_div_iff₀ hq).mpr (by linarith only [hu.2.2.2])))

private theorem lattice_step (hh : 0 < h) (hq : 0 < q) (hr : q*(1+h) = 1)
    (hz : Pay Z) (hab : a ≤ b) (hp : Tail (lattice h q) Z a b (b-a))
    (hd : d ∈ Icc (-h) h) (hb : bid h q d y) :
    Tail (lattice h q) (addStep Z d) a b ((b-a)*y) := by
  intro t r ht
  obtain ⟨ht₀,hr₀⟩ := lattice.nn ht hh hq
  rw [cut_addStep _ _ _ ht₀]
  have h₀ : (∫ x in Ico a b, cut Z t x) ≤ (b-a)*(r*1) := by rw [mul_one]; exact hp ht
  have hm (u : ℝ) (hu : u ≤ y) : (b-a)*u*r ≤ (b-a)*y*r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hab)) hr₀
  rcases le_or_gt 0 d with hd'|hd'
  · let s := d/h
    have hs : s*h = d := div_mul_cancel₀ _ hh.ne'
    have hu := chord hz (div_nonneg hd' hh.le) ((div_le_one hh).mpr hd.2)
      h₀ (ht.down hh.le hr hp hz hab)
    rw [show t-d = (1-s)*t+s*(t-h) by linarith only [hs]]
    exact hu.trans (hm _ (by change (1-s)*1+s*(1+h) ≤ y; linarith only [hs,hb.2.2.1]))
  let s := -d/h
  have hs : s*h = -d := div_mul_cancel₀ _ hh.ne'
  have hl : -d ≤ h := by linarith only [hd.1]
  have hu := chord hz (div_nonneg (neg_nonneg.mpr hd'.le) hh.le)
    ((div_le_one hh).mpr hl) h₀ (hp ht.up)
  rw [show t-d = (1-s)*t+s*(t+h) by linarith only [hs]]
  refine hu.trans (hm _ ?_)
  change (1-s)*1+s*q ≤ y
  linarith only [congrArg (fun v => s*v) hr,congrArg (fun v => q*v) hs,hb.2.2.2]

def latticeSchedule (hh : 0 < h) (hq : 0 < q) (hr : q*(1+h) = 1) : Schedule where
  tests := lattice h q
  origin := origin h q
  nn ht := lattice.nn ht hh hq
  bid := bid h q
  step := by
    rintro Z a b y hz hab hp ⟨w,hw⟩
    obtain ⟨d,hd,hb,hm⟩ := largest hh hq (by linarith only [hr,mul_pos hq hh]) hw
    exact ⟨d,hm,lattice_step hh hq hr hz hab hp hd hb⟩

end StandardMapModerateThreshold.Decay
