module

public import StandardMapModerateThreshold.Gauge.Partition

/-!
# Lower bounds on the product of frequency and velocity
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y t a b r B : ℝ} {hk : 1550 ≤ K k}

open Beam Ripple Swing
open Oscillation (len zeros zeros_card collar_size collar)

variable {w : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}

theorem slow_square (v : Arm k B) : 2.99 ≤ K k*v.ρ^2 := by
  have h := pow_le_pow_left₀ zero_le_one v.minρ 2
  rw [one_pow,mul_pow,ratioLimit_sq v.hi,M_eq] at h
  have hg := mul_le_mul_of_nonneg_right v.hi (sq_nonneg v.ρ)
  linarith only [h,hg]

theorem slow_momentum (v : Arm k B) : 68 ≤ K k*v.ρ := by
  rw [← sq_le_sq₀ (by norm_num) (mul_pos v.kp v.posρ).le,mul_pow,sq (K k),mul_assoc]
  exact le_trans (by norm_num) (mul_le_mul v.hi (slow_square v) (by norm_num) v.kp.le)

def more (x y : Fr) := if x ≤ y then y else x

theorem more_ok {a b : Fr} (ha : a.val ≤ x) (hb : b.val ≤ x) : (more a b).val ≤ x := by
  unfold more; split <;> assumption

theorem more_left (a b : Fr) : a.val ≤ (more a b).val := by
  unfold more; split
  · exact Fr.le.mp (by assumption)
  exact le_rfl

namespace Box

def momentum (A : Box) := more (Fr.nat 68) (more (Fr.nat 1550*A.r) (unit 2990000/A.t))

def limit (A : Box) := A.upper (unit 18020000)
def quick (A : Box) := A.high (unit 18020000)

def degree (A : Box) :=
  Fr.nat 212 + (Fr.nat 82*(A.h+A.t)+Fr.nat 1270*(unit 45300+unit 3400*A.h+
    unit 48700*sqr A.t))/unit 890000

variable {A : Box}

theorem Fits.momentum (h : A.Fits u v) : A.momentum.val ≤ K k*v.ρ := by
  apply more_ok
  · norm_num
    exact slow_momentum _
  apply more_ok
  · norm_num
    exact mul_le_mul v.hi h.floor A.r.nn v.kp.le
  have hp := v.posρ.trans_le h.ceil
  rw [Fr.val_div,div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.ceil (mul_pos v.kp v.posρ).le)
  rw [mul_assoc,← sq,show (unit 2990000).val = 2.99 by norm_num [unit_val]]
  exact slow_square v

theorem momentum_pos (A : Box) : 0 < A.momentum.val :=
  lt_of_lt_of_le (by norm_num) (more_left _ _)

theorem limit_eq (A : Box) :
    A.limit.val = 1+0.0487*A.t.val*18.02 := by rw [limit,upper_eq]; norm_num [unit_val]

theorem quick_eq (A : Box) :
    A.quick.val = A.h.val+(0.0453+0.0034*A.h.val)*18.02 := by rw [quick,high_eq]; norm_num [unit_val]

theorem limit_step (ht : |t| ≤ 18.02) (h : A.Fits u v) :
    v.rate t ≤ A.limit.val*v.ρ := by
  rw [limit_eq]
  exact (slow_range v ht ht h.ceil).2

theorem quick_step (ht : |t| ≤ 18.02) (h : A.Fits u v) :
    u.rate t ≤ A.quick.val := by
  rw [quick_eq]
  exact cap_rate _ ht ht h.right

theorem lower_eq (h : A.t.val ≤ 0.6) : A.lower.val = 1-0.0487*A.t.val*18.02 := by
  have he : unit 48700*A.t*unit 18020000 ≤ 1 := by
    apply Fr.le.mpr; norm_num [unit_val]; linarith only [h]
  rw [lower,Fr.val_sub he]
  norm_num [unit_val]

theorem lower_pos (h : A.t.val ≤ 0.6) : 0 < A.lower.val := by
  rw [lower_eq h]; linarith only [h]

theorem floor_step (ht : |t| ≤ 18.02) (h : A.Fits u v) (he : A.t.val ≤ 0.6) :
    A.lower.val*v.ρ ≤ v.rate t := by
  rw [lower_eq he]
  exact (slow_range v ht ht h.ceil).1

theorem detector (h : A.Fits u v) (hK : K k ≤ 10000) (hx : Centered x) (w : ℝ) :
    ∃ P : Polynomial ℝ, (P.natDegree:ℝ) ≤ A.degree.val ∧ TrialSign u v w x 0 P := by
  let t := (exponent u v + 98)/0.89
  have ht : 0 ≤ t := by
    unfold t exponent
    have := u.power_pos
    have := v.power_pos
    positivity
  have hh : exponent u v+98 ≤ 0.89*(⌈t⌉₊:ℝ) := by
    rw [mul_comm,← div_le_iff₀ (by norm_num)]
    exact Nat.le_ceil _
  obtain ⟨P,hP,hp⟩ := hit_detector u v hK hx w (by norm_num : |(0:ℝ)| ≤ 64) hh
  refine ⟨P,?_,hp⟩
  have ha : exponent u v ≤ 82*(A.h.val+A.t.val)+1270*(0.0453+0.0034*A.h.val +
      0.0487*A.t.val^2) := by
    apply (add_le_add (u.power_le h.right) (v.power_le h.ceil)).trans
    unfold Arm.power Arm.changeBound
    linarith only [min_le_right (0.0487*A.h.val^2) (0.0453+0.0034*A.h.val),
      min_le_left (0.0487*A.t.val^2) (0.0453+0.0034*A.t.val)]
  apply (Nat.cast_le.mpr hP).trans
  have hh := Nat.ceil_lt_add_one ht
  change (⌈t⌉₊:ℝ) < (exponent u v+98)/0.89+1 at hh
  norm_num [degree,unit_val]
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by norm_num)] at hh
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num)]
  linarith only [hh,ha]

theorem degree_small (h : A.h.val ≤ 3) (ht : A.t.val ≤ 0.6) : A.degree.val ≤ 700 := by
  have hq := pow_le_pow_left₀ A.t.nn ht 2
  norm_num [degree,unit_val]
  linarith only [h,ht,hq]

theorem collar_bound (h : A.h.val ≤ 3) (ht : A.t.val ≤ 0.6)
    (hk : 1550 ≤ K k) (hp : (P.natDegree:ℝ) ≤ A.degree.val) :
    len (collar (zeros P) (margin k)) a b ≤ 0.00001 := by
  have hh : ((zeros P).card:ℝ) ≤ 700 :=
    (Nat.cast_le.mpr (zeros_card P)).trans (hp.trans (degree_small h ht))
  apply (collar_size _ (margin_pos k).le a b).trans
  exact (mul_le_mul hh (mul_le_mul_of_nonneg_left (margin_small hk) (by norm_num))
    (by have := margin_pos k; positivity) (by norm_num)).trans (by norm_num)

end Box

end StandardMapModerateThreshold.Gauge

/-!
## Certificates for the slow marginal and its angular deficit
-/

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r B : ℝ} {n : ℕ}

open Beam Ripple Swing
open Oscillation (len)

variable {p q : ℝ}
variable {u v : Arm k B}

structure Plan where
  y : Fr
  p : Fr
  q : Fr
  n : ℕ
  quads : Quads

namespace Plan

def mean (p : Plan) := (unit 840 + Fr.nat 2*p.p + p.q)/Fr.nat 4
def cut (p : Plan) (A : Box) := A.lower * p.y
def factor (p : Plan) (A : Box) := unit 6650*A.limit/(p.cut A)
def speed (A : Box) := A.lower*A.r
def variation (A : Box) :=
  1/(speed A) + unit 47000 / sqr A.lower * Fr.nat 9
def time (A : Box) := A.limit*A.t*Fr.nat 18

def missing (p : Plan) (A : Box) :=
  if p.n = 0 then p.mean*Fr.nat 18 + drift p.mean*variation A
  else Fr.nat p.n*(p.mean*unit 500000)/speed A

def narrow (A : Box) := unit 7650*Fr.nat 18 + unit 3800 * variation A

def checkSlow (p : Plan) (A : Box) : Bool :=
  decide (0 < p.y) &&
  width (unit 1310 + p.y*unit 500000) p.p && width (unit 1310 + p.y) p.q &&
  decide (p.mean ≤ unit 500000) &&
  (decide (p.n = 0) || decide (time A ≤ Fr.nat p.n*unit 500000))

structure Valid (p : Plan) (A : Box) : Prop where
  yp : 0 < p.y.val
  mid : Width (0.00131+p.y.val*0.5) p.p.val
  top : Width (0.00131+p.y.val) p.q.val
  small : p.mean.val ≤ 0.5
  short : p.n = 0 ∨ (time A).val ≤ p.n*0.5

variable {p : Plan} {A : Box}

theorem valid (h : p.checkSlow A) : p.Valid A := by
  simp only [checkSlow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hy,hm⟩,ht⟩,hs⟩,he⟩ := h
  refine ⟨Fr.pos hy,?_,?_,?_,?_⟩
  · have hh := width_ok hm
    norm_num [unit_val] at hh ⊢
    exact hh
  · have hh := width_ok ht
    norm_num [unit_val] at hh ⊢
    exact hh
  · have hh := Fr.le.mp hs
    norm_num [unit_val] at hh ⊢
    exact hh
  rcases he with he|he
  · exact Or.inl he
  right
  have hh := Fr.le.mp he
  norm_num [unit_val] at hh ⊢
  exact hh

theorem mean_eq (p : Plan) :
    (0.00084+2*p.p.val+p.q.val)/4 = p.mean.val := by norm_num [mean,unit_val]

theorem time_max (ha : A.Fits u v) (J : Span x a b) (h : b-a = 18) :
    v.phase b-v.phase a ≤ (time A).val := by
  apply ((J.curve v).upper (a:=A.limit.val*v.ρ) (fun _ hz =>
    Box.limit_step (J.bound (Ioo_subset_Icc_self hz)) ha)).trans
  simp only [h,time,Fr.val_mul,Fr.val_nat,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha.ceil A.limit.nn) (by norm_num)

theorem variation_bound (ha : A.Fits u v) (hr : 0 < A.r.val) (ht : A.t.val ≤ 0.6) :
    1/(A.lower.val*v.ρ)+0.047*v.ρ^2/(A.lower.val*v.ρ)^2*18/2 ≤ (variation A).val := by
  have hy := Box.lower_pos ht
  have hh := v.posρ
  rw [show 0.047*v.ρ^2/(A.lower.val*v.ρ)^2*18/2 = 0.047/A.lower.val^2*9 by field_simp;ring]
  norm_num [variation,speed,unit_val]
  simpa using one_div_le_one_div_of_le (mul_pos hy hr)
    (mul_le_mul_of_nonneg_left ha.floor hy.le)

theorem edge_bound (ha : A.Fits u v) (hr : 0 < A.r.val) (ht : A.t.val ≤ 0.6)
    (J : Span x a b) (h : b-a = 18) :
    len (edge v 0.012) a b ≤ (narrow A).val := by
  have he : Width 0.012 0.00765 := Width.cube (by norm_num) (by norm_num) (by norm_num)
  have hw : ∀ q ∈ Icc (0:ℝ) 0.00765, 0.5*q*(1-q) ≤ 0.0038 := by
    intro q hq
    nlinarith only [hq.2]
  apply (edge_mass J (mul_pos (Box.lower_pos ht) v.posρ)
    (fun _ hz => Box.floor_step (J.bound hz) ha ht) he hw).trans
  rw [h]
  simp only [narrow,Fr.val_mul,Fr.val_nat,Fr.val_add,
    show (unit 7650).val = 0.00765 by norm_num [unit_val],
    show (unit 3800).val = 0.0038 by norm_num [unit_val],Nat.cast_ofNat]
  gcongr
  exact variation_bound ha hr ht

def clip (p : Plan) (A : Box) (v : Arm k B) := (p.cut A).val*v.ρ

theorem Valid.cut_pos (hp : p.Valid A) (ht : A.t.val ≤ 0.6) : 0 < (p.cut A).val := by
  rw [cut,Fr.val_mul]; exact mul_pos (Box.lower_pos ht) hp.yp

theorem Valid.clip_pos (hp : p.Valid A) (ht : A.t.val ≤ 0.6) (v : Arm k B) :
    0 < p.clip A v := mul_pos (hp.cut_pos ht) v.posρ

theorem clip_eq (p : Plan) (A : Box) (v : Arm k B) :
    p.clip A v = A.lower.val*v.ρ*p.y.val := by
  rw [clip,cut,Fr.val_mul,mul_right_comm]

theorem Valid.factor_eq (hp : p.Valid A) (ht : A.t.val ≤ 0.6) (v : Arm k B) :
    0.00665*(A.limit.val*v.ρ) = (p.factor A).val * p.clip A v := by
  rw [factor,Fr.val_div,Fr.val_mul,clip,← mul_assoc _ (p.cut A).val,div_mul_cancel₀ _ (hp.cut_pos ht).ne',
    show (unit 6650).val=0.00665 by norm_num [unit_val],mul_assoc]

theorem shade_bound (ha : A.Fits u v) (hr : 0 < A.r.val) (ht : A.t.val ≤ 0.6)
    (J : Span x a b) (h : b-a = 18) (hp : p.Valid A) :
    18 - (p.missing A).val ≤ ∫ z in Ioo a b, shade v (p.clip A v) z := by
  have hm := mul_pos (Box.lower_pos ht) v.posρ
  have hf : ∀ z ∈ Icc a b, A.lower.val*v.ρ ≤ v.rate z := fun _ hz => Box.floor_step (J.bound hz) ha ht
  have hy := (clip_eq p A v).le
  unfold missing
  split
  next hn =>
    have hd := drop_mass hp.yp hp.mid hp.top (mean_eq p).le hp.small
    apply le_trans _ (shade_floor J (hp.clip_pos ht v) hm hf hy hd)
    have hl : p.mean ≤ 1 := Fr.le.mpr (by rw [Fr.val_one]; linarith only [hp.small])
    have he := (drift p.mean).nn
    rw [drift_eq hl] at he
    rw [h,Fr.val_add,Fr.val_mul,Fr.val_mul,Fr.val_nat,Nat.cast_ofNat,drift_eq hl]
    exact sub_le_sub_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (variation_bound ha hr ht) he) _) _
  next hn =>
    have hh := (time_max ha J h).trans (hp.short.resolve_left hn)
    apply le_trans _ (shade_short J (hp.clip_pos ht v) hm hf hy hp.mid hp.top (mean_eq p).le hh)
    rw [h,Fr.val_div,Fr.val_mul,Fr.val_nat,Fr.val_mul,speed,Fr.val_mul,
      show (unit 500000).val = 0.5 by norm_num [unit_val]]
    apply sub_le_sub_left
    have := p.mean.nn
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (Box.lower_pos ht) hr)
      (mul_le_mul_of_nonneg_left ha.floor (Box.lower_pos ht).le)

end Plan

end StandardMapModerateThreshold.Gauge

/-!
## Summing the comparison and variation costs
-/

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x t a b r B : ℝ} {hk : 1550 ≤ K k}

open Beam Ripple Swing
open Oscillation (zeros zeros_card)

variable {p w : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}

namespace Plan

def count (A : Box) :=
  A.degree + Fr.nat 2*(A.quick*Fr.nat 18) + Fr.nat 4*time A + Fr.nat 12

def rootCharge (p : Plan) (A : Box) :=
  count A*(unit 250000*(1/(A.momentum*p.cut A)))

def rateCharge (p : Plan) (A : Box) :=
  unit 250000*(unit 47200/(Fr.nat 1550*sqr (p.cut A)))*Fr.nat 18

def passing (p : Plan) (A : Box) : Bool :=
  decide (unit 765000 + p.quads.total A + p.rootCharge A + p.rateCharge A +
    p.factor A*narrow A + unit 499450*p.missing A ≤ unit 499450*Fr.nat 18)

variable {p : Plan} {A : Box}

theorem root_charge (ha : A.Fits u v) (ht : A.t.val ≤ 0.6)
    (J : Span x a b) (h : b-a = 18) (hp : p.Valid A) (hP : (P.natDegree:ℝ) ≤ A.degree.val) :
    (index (zeros P) b-index (zeros P) a + 2*(u.phase b-u.phase a) +
      4*(v.phase b-v.phase a) + 12) * (0.25*(1/(K k*p.clip A v))) ≤ (p.rootCharge A).val := by
  have hm := hp.cut_pos ht
  have hc := hp.clip_pos ht v
  have hu := (J.curve u).upper (a:=A.quick.val) (fun _ hz =>
    Box.quick_step (J.bound (Ioo_subset_Icc_self hz)) ha)
  rw [h] at hu
  have hs := (index_le (zeros P) a b).trans ((Nat.cast_le.mpr (zeros_card P)).trans hP)
  have hh : index (zeros P) b-index (zeros P) a + 2*(u.phase b-u.phase a) +
      4*(v.phase b-v.phase a) + 12 ≤ (count A).val := by
    simp only [count,Fr.val_add,Fr.val_mul,Fr.val_nat,Nat.cast_ofNat]
    linarith only [hu,hs,time_max ha J h]
  rw [rootCharge,Fr.val_mul,Fr.val_mul,Fr.val_div,Fr.val_one,Fr.val_mul,
    show (unit 250000).val = 0.25 by norm_num [unit_val]]
  have := v.kp
  apply mul_le_mul hh _ (by positivity) (count A).nn
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply one_div_le_one_div_of_le (mul_pos A.momentum_pos hm)
  apply (mul_le_mul_of_nonneg_right ha.momentum hm.le).trans_eq
  rw [clip,mul_assoc,mul_comm v.ρ]

theorem rate_charge (ht : A.t.val ≤ 0.6) (h : b-a = 18) (hp : p.Valid A) (v : Arm k B) :
    0.25*fee v (p.clip A v)*(b-a) ≤ (p.rateCharge A).val := by
  have hm := hp.cut_pos ht
  have hc := v.posρ
  have hk := v.kp
  have hh : fee v (p.clip A v) = 0.0472/(K k*(p.cut A).val^2) := by
    rw [fee,clip]; field_simp
  rw [hh,h,rateCharge]
  simp only [Fr.val_mul,Fr.val_div,Fr.val_nat,val_sqr,Nat.cast_ofNat,
    show (unit 47200).val = 0.0472 by norm_num [unit_val],
    show (unit 250000).val = 0.25 by norm_num [unit_val]]
  gcongr
  exact v.hi

theorem summed (ha : A.Fits u v) (ht : A.t.val ≤ 0.6) (hx : Centered x)
    (hp : p.Valid A) (hq : p.quads.check A) (hK : K k ≤ 10000)
    (hP : TrialSign u v w x 0 P) :
    toll u v P x w (p.factor A).val (p.clip A v) (x-9) (x+9) ≤
      (p.quads.total A).val + 4*(0.75/(K k*p.clip A v)) := by
  apply Quads.total_sound hx (toll_tiles _ _ _ _ _ _ _ _ _) ha hq
  exact fun _ _ J _ he => shells J hK hP (hp.clip_pos ht v)
    (fun _ hz => Box.limit_step (J.bound hz) ha) (mul_nonneg A.limit.nn v.posρ.le)
    (hp.factor_eq ht v).le he

theorem passing_ok (h : p.passing A) :
    0.765 + (p.quads.total A).val + (p.rootCharge A).val + (p.rateCharge A).val +
      (p.factor A).val*(narrow A).val + 0.49945*(p.missing A).val ≤ 0.49945*18 := by
  have hi := Fr.le.mp (of_decide_eq_true h)
  simp only [Fr.val_add,Fr.val_mul,Fr.val_nat,Nat.cast_ofNat,
    show (unit 765000).val = 0.765 by norm_num [unit_val],
    show (unit 499450).val = 0.49945 by norm_num [unit_val]] at hi
  exact hi

theorem exclusion (ha : A.Fits u v) (hr : 0 < A.r.val) (ht : A.t.val ≤ 0.6)
    (hu : A.h.val ≤ 3) (hx : Centered x) (hp : p.Valid A)
    (hq : p.quads.check A) (hh : p.passing A) (hK : K k ≤ 10000) (w : ℝ) :
    Gap u v w x := by
  obtain ⟨P,hdeg,hP⟩ := Box.detector ha hK hx w
  have J : Span x (x-9) (x+9) :=
    ⟨hx,by linarith,(patch_endpoints x).1,(patch_endpoints x).2⟩
  have h : x+9-(x-9)=18 := by ring
  apply gap_of_len u v w x (Ioo_subset_Icc_self.trans J.part)
  have hc := Box.collar_bound (a:=x-9) (b:=x+9) hu ht v.hi hdeg
  have ht' := summed ha ht hx hp hq hK hP
  unfold Swing.toll at ht'
  rw [div_eq_mul_one_div 0.75] at ht'
  linarith only [hc,ht',shade_bound ha hr ht J h hp,root_charge ha ht J h hp hdeg,
    rate_charge ht h hp v,passing_ok hh,mul_le_mul_of_nonneg_left (edge_bound ha hr ht J h)
      (p.factor A).nn]

def validBox (p : Plan) (A : Box) := decide (1 ≤ A.l) && decide (A.h ≤ Fr.nat 3) &&
  decide (0 < A.r) && decide (A.t ≤ unit 600000) &&
  p.checkSlow A && p.quads.check A && p.passing A

def Proves (A : Box) := ∀ ⦃k B : ℝ⦄ (u v : Arm k B), K k ≤ 10000 →
  u.ρ ∈ Icc A.l.val A.h.val → v.ρ ∈ Icc A.r.val A.t.val →
    ∀ w x, Centered x → Gap u v w x

theorem validBox_sound (hp : p.validBox A) : Proves A := by
  simp only [validBox,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨hl,hu⟩,hr⟩,ht⟩,hs⟩,hq⟩,hh⟩ := hp
  intro k B u v hK h₁ h₂ w x hx
  have he : A.Fits u v :=
    ⟨by simpa using Fr.le.mp hl,h₁.1,h₁.2,h₂.1,h₂.2⟩
  have ht' := Fr.le.mp ht
  apply exclusion he (Fr.pos hr) _ (by simpa using Fr.le.mp hu) hx (valid hs) hq hh hK w
  norm_num [unit_val] at ht' ⊢
  exact ht'

end Plan

end StandardMapModerateThreshold.Gauge

/-!
## Joining velocity rectangles along a sloping boundary
-/

namespace StandardMapModerateThreshold.Gauge

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x t r s B : ℝ}

open Beam Ripple Swing

variable {d p w : ℝ}
variable {u v : Arm k B}

namespace Box

def reduce (A : Box) (r : ℕ) : Box := { A with t := unit r }
def left (A : Box) (r : ℕ) : Box := { A with h := unit r }
def right (A : Box) (r : ℕ) : Box := { A with l := unit r }
def raise (A : Box) (r : ℕ) : Box := { A with r := unit r }

def top (A : Box) (d : ℕ) : Bool :=
  decide (A.t ≤ unit d) || decide (unit 225000*A.h ≤ unit d + unit 125000)

def Goal (A : Box) := ∀ ⦃k B : ℝ⦄ (u v : Arm k B), K k ≤ 10000 →
  u.ρ ∈ Icc A.l.val A.h.val → v.ρ ∈ Icc A.r.val A.t.val →
    v.ρ ≤ 0.225*u.ρ-0.125 → ∀ w x, Centered x → Gap u v w x

end Box

inductive Tree where
  | leaf (r : ℕ) (p : Plan)
  | empty
  | fast (s : ℕ) (l r : Tree)
  | slow (s : ℕ) (l r : Tree)

namespace Tree

def valid : Tree → Box → Bool
  | .leaf r p,A => A.top r && p.validBox (A.reduce r)
  | .empty,A => decide (unit 225000*A.h < A.r + unit 125000)
  | .fast s l r,A => valid l (A.left s) && valid r (A.right s)
  | .slow s l r,A => valid l (A.reduce s) && valid r (A.raise s)

theorem sound (t : Tree) (A : Box) (h : t.valid A) : A.Goal := by
  induction t generalizing A with
  | empty =>
    intro k B u v _ hf hs hw
    have hi := Fr.lt.mp (of_decide_eq_true h)
    simp only [Fr.val_mul,Fr.val_add,show (unit 225000).val=0.225 by norm_num [unit_val],
      show (unit 125000).val=0.125 by norm_num [unit_val]] at hi
    exfalso
    linarith only [hi,hf.2,hs.1,hw]
  | leaf s p =>
    intro k B u v hK hf hs hw
    rw [valid,Bool.and_eq_true] at h
    apply Plan.validBox_sound h.2 u v hK hf
    refine ⟨hs.1,?_⟩
    change v.ρ ≤ (unit s).val
    have ht := h.1
    simp only [Box.top,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases ht with ht|ht
    · exact hs.2.trans (Fr.le.mp ht)
    have hi := Fr.le.mp ht
    simp only [Fr.val_mul,Fr.val_add,show (unit 225000).val=0.225 by norm_num [unit_val],
      show (unit 125000).val=0.125 by norm_num [unit_val]] at hi
    linarith only [hi,hf.2,hw]
  | fast s _ _ hl hr =>
    rw [valid,Bool.and_eq_true] at h
    intro k B u v hK hf hs hw
    rcases le_total u.ρ (unit s).val with he|he
    · exact hl _ h.1 u v hK ⟨hf.1,he⟩ hs hw
    exact hr _ h.2 u v hK ⟨he,hf.2⟩ hs hw
  | slow s _ _ hl hr =>
    rw [valid,Bool.and_eq_true] at h
    intro k B u v hK hf hs hw
    rcases le_total v.ρ (unit s).val with he|he
    · exact hl _ h.1 u v hK hf ⟨hs.1,he⟩ hw
    exact hr _ h.2 u v hK hf ⟨he,hs.2⟩ hw

end Tree

def range : Box := ⟨unit 1000000,unit 3000000,unit 17000,unit 550000⟩
theorem complete (h : range.Goal) (hK : K k ≤ 10000) (hw : 1 ≤ u.ρ)
    (hv : v.ρ ≤ 0.225*u.ρ-0.125) (w x : ℝ) (hx : Centered x) : Gap u v w x := by
  refine h u v hK ?_ ?_ hv w x hx
  · norm_num [range,unit_val]
    exact ⟨hw,u.maxρ⟩
  norm_num [range,unit_val]
  constructor <;> linarith only [hv,u.maxρ,v.small_lower hK]

end StandardMapModerateThreshold.Gauge
