module

public import StandardMapModerateThreshold.Traverse.Change

/-!
# Accounting for the faster first angle
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Traverse

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b L s C D B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (divide zeros zeros_card)

variable {S : Set ℝ} {q : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {F : Track u x} {G : Track v x}
open Turn

variable {Z : ℝ → ℝ} {D : Polynomial ℝ}
open Scorecard (Metering)
open Scorecard (rank_cap)
open Vault

theorem reverse_test (J : Window F a b) (h : Lead u v a b) (hp : Quarter u.phase a b) :
    Line (rel v u 0.917) a b := by
  obtain ⟨P,hP,he⟩ := (test J h hp (q:=1/0.917) (by constructor <;> norm_num)).neg
  refine ⟨P,hP,fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := he z hz
  unfold rel at *
  rw [h₁,h₂]
  constructor <;> constructor <;> intro h <;> linarith only [h]

theorem meter (J : Pair F G a b) (hF : Accurate F) (hG : Accurate G)
    (hl : Line (rel u v 0.917) a b) :
    ∃ D : Polynomial ℝ, D.natDegree ≤ 1 ∧ Metering F G D a b := by
  obtain ⟨D,hD,he⟩ := hl
  refine ⟨D,hD,J,?_,?_⟩ <;> intro z hz <;>
    rw [speed_eq hF (J.slow.onTrack _ hz),speed_eq hG (J.fast.onTrack _ hz),
      mul_left_comm 0.917,mul_lt_mul_iff_right₀ u.kp]
  · simpa only [rel,sub_pos] using (he _ hz).1
  simpa only [rel,sub_neg] using (he _ hz).2

theorem pay (J : Pair F G a b) (hF : Accurate F) (hG : Accurate G)
    (hl : Line (rel u v 0.917) a b) (ho : Offer u v x S Z) (hc : 0 < C)
    (hp : Quarter u.phase a b) : bill u v C S Z a b ≤ 0.531543*(1/(K k*C)) := by
  obtain ⟨D,hD,hm⟩ := meter J hF hG hl
  rw [show (0.531543:ℝ) = 0.4075+0.124043 by norm_num]
  apply Vault.charge ho hm hc hp
  have hh : (D.natDegree:ℝ) ≤ 1 := by exact_mod_cast hD
  linarith only [rank_cap D a b,hh]

theorem pair (J : Window F a b) (J' : Window G a b) (h : Lead u v a b)
    (hp : Quarter u.phase a b) (hq : Quarter v.phase a b) (hF : Accurate F) (hG : Accurate G)
    (ho : Offer u v x S Z) (ho' : Offer v u x S Z) (hc : 0 < C) :
    bill u v C S Z a b ≤ 1.063086*(1/(K k*C)) := by
  obtain ⟨P,hP,he⟩ := order J J' h hp hF hG
  have := u.kp
  have ht := bill_tiles u v hc ho.meas Z a b
  have hh : 0 ≤ 0.531543*(1/(K k*C)) := by positivity
  have hz : ((zeros P).card:ℝ)+1 ≤ 2 := by
    have hi : ((zeros P).card:ℝ) ≤ 1 := by exact_mod_cast (zeros_card P).trans hP
    linarith only [hi]
  apply le_trans _ ((mul_le_mul_of_nonneg_right hz hh).trans_eq (by ring))
  apply divide (L:=Vault.bill u v C S Z) (zeros P) J.ab hh (fun hs hz hz' ht' => ht hs hz hz' ht')
  intro s t hs hst ht hn
  rcases he hs hst ht hn with H|H
  · exact pay H hF hG (test H.slow (h.sub hs ht) (hp.sub hs ht) (by constructor <;> norm_num))
      ho hc (hp.sub hs ht)
  rw [bill_swap]
  exact pay H hG hF (reverse_test H.fast (h.sub hs ht) (hp.sub hs ht)) ho' hc (hq.sub hs ht)

theorem strip (hK : K k ≤ 10000) (J : Swing.Span x a b)
    (hu : u.ρ ∈ Icc 0.05 0.5) (hv : v.ρ ∈ Icc 0.05 0.5)
    (h : Lead u v a b) (ho : Offer u v x S Z) (ho' : Offer v u x S Z) (hc : 0 < C) :
    bill u v C S Z a b ≤ grid u v a b*(1.063086*(1/(K k*C))) := by
  have := u.kp
  apply per J ho.meas hc ho.mono (by positivity)
  intro s t hs hst ht hp hq hl hr
  have hh := J.sub hs hst ht
  obtain ⟨F,hF,H⟩ := choose_window (Fit.direct u J.center hK) hh hu hl
  obtain ⟨G,hG,H'⟩ := choose_window (Fit.direct v J.center hK) hh hv hr
  apply pair H H' (h.sub hs ht) hp hq _ _ ho ho' hc
  · unfold Accurate; rw [hF]; rfl
  unfold Accurate; rw [hG]; rfl

end StandardMapModerateThreshold.Traverse

/-!
## Angular travel on an interval with bounded total endpoint distance
-/

namespace StandardMapModerateThreshold.Traverse

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b r L B : ℝ}

open Beam Ripple Swing Twist

variable {d m μ : ℝ}
variable {u v : Arm k B}

open Turn
open Scorecard (price)
open Vault

def travel (r d : ℝ) := (r+0.047*r^2*(d/2+0.02))*d

theorem ceiling (u : Arm k B) (ht : |t| ≤ 18.02) (hu : u.ρ ≤ r) :
    u.rate t ≤ r+0.047*r^2*|t| := by
  have h := (abs_le.mp (u.rate_step (by norm_num : |(0:ℝ)| ≤ 18.02) ht)).2
  rw [sub_zero,u.rate_zero] at h
  have hh : u.rate t ≤ u.ρ+0.047*u.ρ^2*|t| := by linarith only [h]
  apply hh.trans
  have := u.posρ
  gcongr

theorem band (u : Arm k B) (ht : |t| ≤ 18.02) (hu : u.ρ ≤ r) (hl : m ≤ u.ρ)
    (hh : |t| ≤ d) : u.rate t ∈ Icc (m-0.047*r^2*d) (r+0.047*r^2*d) := by
  have h := (abs_le.mp (u.rate_step (by norm_num : |(0:ℝ)| ≤ 18.02) ht)).1
  rw [sub_zero,u.rate_zero] at h
  have := u.posρ
  have hw : 0.047*u.ρ^2*|t| ≤ 0.047*r^2*d := by gcongr
  refine ⟨by linarith only [hw,h,hl],(ceiling u ht hu).trans ?_⟩
  gcongr

theorem reflected (h : |a|+|b| ≤ b-a+0.04) (hz : z ∈ Icc a b) :
    |z|+|a+b-z| ≤ b-a+0.04 := by
  rcases le_total 0 z with h₁|h₁ <;> rcases le_total 0 (a+b-z) with h₂|h₂ <;>
    first | rw [abs_of_nonneg h₁] | rw [abs_of_nonpos h₁]
  all_goals first | rw [abs_of_nonneg h₂] | rw [abs_of_nonpos h₂]
  all_goals linarith only [hz.1,hz.2,h,le_abs_self a,le_abs_self b,neg_le_abs a,neg_le_abs b]

theorem phase (J : Swing.Span x a b) (hu : u.ρ ≤ r) (h : |a|+|b| ≤ b-a+0.04) :
    u.phase b-u.phase a ≤ travel r (b-a) := by
  let L := r+0.047*r^2*((b-a)/2+0.02)
  have he (z : ℝ) (hz : z ∈ Icc a b) : u.rate z + u.rate (a+b-z) ≤ 2*L := by
    have hh : a+b-z ∈ Icc a b := ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
    unfold L
    linarith only [ceiling u (J.bound hz) hu,ceiling u (J.bound hh) hu,
      mul_le_mul_of_nonneg_left (reflected h hz) (sq_nonneg r)]
  have hi := u.rate_cont.intervalIntegrable (μ:=volume) a b
  have hj := (u.rate_cont.comp (continuous_const.sub continuous_id' :
    Continuous (fun z => a+b-z))).intervalIntegrable (μ:=volume) a b
  have hh := intervalIntegral.integral_mono_on J.ab (hi.add hj) intervalIntegrable_const he
  simp only [Pi.sub_apply,Function.comp_apply] at hh
  change IntervalIntegrable (fun z => u.rate (a+b-z)) volume a b at hj
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_comp_sub_left,
    add_sub_cancel_right,add_sub_cancel_left,intervalIntegral.integral_const,smul_eq_mul] at hh
  rw [← (J.curve u).length,oo_eq J.ab]
  change _ ≤ L*(b-a)
  linarith only [hh]

structure Chunk (x a b : ℝ) : Prop extends Swing.Span x a b where
  average : |a|+|b| ≤ b-a+0.04
  span : ∀ z ∈ Icc a b, |z| ≤ b-a+0.02

theorem full (h : Centered x) : Chunk x (x-9) (x+9) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |x| ≤ 9.02 from h)
  refine ⟨⟨h,by linarith only,(patch_endpoints x).1,(patch_endpoints x).2⟩,?_,?_⟩
  · rw [abs_eq_max_neg,abs_eq_max_neg,← max_add_add_left,← max_add_add_right,← max_add_add_right]
    simp only [max_le_iff]
    exact ⟨⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩,
      ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩⟩
  intro z hz
  exact abs_le.mpr ⟨by linarith only [hz.1,h₁],by linarith only [hz.2,h₂]⟩

def count (r d : ℝ) := 4*(travel 0.5 d+travel r d)+3
def power (r : ℝ) := 82*r+1270*(0.0487*r^2)
def price (r : ℝ) := 212+(power 0.5+power r)/0.89
def cost (r : ℝ) := price r+36+2*(travel 0.5 18+travel r 18)

theorem count_bound (J : Chunk x a b) (hu : u.ρ ≤ 0.5) (hv : v.ρ ≤ r) :
    grid u v a b ≤ count r (b-a) := by
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (add_le_add (phase J.toSpan hu J.average)
    (phase J.toSpan hv J.average)) (by norm_num)

theorem pow_le (u : Arm k B) (hu : u.ρ ≤ r) : Arm.power u.ρ ≤ power r := by
  apply (u.power_le hu).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

theorem degree_le (u : Arm k B) (hu : u.ρ ≤ 0.5) : Twist.degree u.ρ ≤ 98.54 := by
  rw [Twist.degree,div_le_iff₀ (by norm_num)]
  apply (add_le_add_left (pow_le u hu) 33).trans
  norm_num [power]

theorem price_bound (hu : u.ρ ≤ 0.5) (hv : v.ρ ≤ r) : quoted u v ≤ price r := by
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add (pow_le u hu) (pow_le v hv))
    (by norm_num))

theorem cost_bound (hx : Centered x) (hu : u.ρ ≤ 0.5) (hv : v.ρ ≤ r) :
    Vault.cap u v x ≤ cost r := by
  have he := count_bound (full hx) hu hv
  rw [show x+9-(x-9) = 18 by ring] at he
  unfold count grid at he
  unfold cost Vault.cap
  linarith only [price_bound hu hv,he]

theorem collar_cost (hu : u.ρ ≤ 0.5) (hv : v.ρ ≤ 0.5) :
    12*quoted u v*margin k ≤ 0.00003 := by
  have h₁ : quoted u v ≤ 340 := (price_bound hu hv).trans (by norm_num [price,power])
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 12))
    (margin_small u.hi) (margin_pos k).le (by norm_num)).trans (by norm_num)

end StandardMapModerateThreshold.Traverse

/-!
## Net length from the two joint clock bounds
-/

namespace StandardMapModerateThreshold.Traverse

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x a b r C B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (len)

variable {S : Set ℝ} {d p w : ℝ}
variable {u v : Arm k B}
variable {c : ℝ}

open Turn

variable {Z : ℝ → ℝ}
open Scorecard (price)
open Scorecard (rank_cap)
open Vault

def swing (r d : ℝ) := 0.4075*(197.08+count r d)+0.124043*394.16

def costAt (r d c p : ℝ) := (p+0.0815*cost r)/(1550*c) +
  0.4075*(0.0472*0.5^2/(1550*c^2)+0.0472*r^2/(1550*c^2))*d

theorem slice_discount (hK : K k ≤ 10000) (J : Chunk x a b)
    (hu : u.ρ ∈ Icc 0.05 0.5) (hv : v.ρ ∈ Icc 0.05 0.5)
    (hr : v.ρ ≤ r) (ho : Offer u v x S Z) (ho' : Offer v u x S Z) (hc : 0 < C) :
    bill u v C S Z a b ≤ swing r (b-a)*(1/(K k*C)) := by
  obtain ⟨U,hU⟩ := has_fit u J.center hK
  obtain ⟨V,hV⟩ := has_fit v J.center hK
  have h₁ := degree_le u hu.2
  have h₂ := degree_le v hv.2
  have hi := Vault.slice ho ho' J.toSpan U V hU hV hu hv hc h₁ h₂
  have h₃ := (rank_cap (compareAt U V 0.917) a b).trans (size U V 0.917 h₁ h₂)
  have h₄ := (rank_cap (compareAt V U 0.917) a b).trans (size V U 0.917 h₂ h₁)
  have hp := one_div_pos.mpr (mul_pos u.kp hc)
  unfold swing
  unfold Vault.bill at hi ⊢
  unfold levies at hi
  linarith only [hi,mul_le_mul_of_nonneg_right h₃ hp.le,mul_le_mul_of_nonneg_right h₄ hp.le,
    mul_le_mul_of_nonneg_right (count_bound J hu.2 hr) hp.le]

theorem fee_le (u : Arm k B) (hu : u.ρ ≤ r) (hc : 0 < C) :
    fee u C ≤ 0.0472*r^2/(1550*C^2) := by
  have := u.posρ
  have := u.hi
  unfold Swing.fee
  gcongr

theorem discount (J : Chunk x a b) (hu : u.ρ ≤ 0.5) (hv : v.ρ ≤ 0.5) (hr : v.ρ ≤ r)
    (hc : 0 < C) (hs : len S a b ≤ len (vacant u v w x) a b + 12*quoted u v*margin k)
    (hz : Z b-Z a ≤ 0.0815*Vault.cap u v x)
    (hp : 0 ≤ p) (hb : bill u v C S Z a b ≤ p*(1/(K k*C))) :
    0.14822*(net u C a b+net v C a b-(b-a)) - len (vacant u v w x) a b ≤
      0.00003 + costAt r (b-a) C p := by
  have hh := u.kp
  have he := hz.trans (mul_le_mul_of_nonneg_left (cost_bound J.center hu hr) (by norm_num))
  have hm : 0 ≤ cost r := by
    have hr' := v.posρ.trans_le hr
    unfold cost price power travel; positivity
  have hi : p*(1/(K k*C))+1/(K k*C)*(Z b-Z a) ≤ (p+0.0815*cost r)/(1550*C) := by
    rw [mul_comm _ (Z b-Z a),← add_mul,← div_eq_mul_one_div]
    exact div_le_div₀ (by positivity) (add_le_add le_rfl he) (by positivity)
      (mul_le_mul_of_nonneg_right u.hi hc.le)
  have h₁ := add_le_add (fee_le u hu hc) (fee_le v hr hc)
  unfold costAt
  unfold Vault.bill at hb
  linarith only [hb,hi,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr J.ab),hs,collar_cost hu hv]

theorem count_nn (hr : 0 ≤ r) (hd : 0 ≤ d) : 0 ≤ count r d := by
  unfold count travel; positivity

theorem collect (hK : K k ≤ 10000) (J : Chunk x a b) (hu : u.ρ = 0.5)
    (hv : v.ρ ∈ Icc 0.05 0.5) (hr : v.ρ ≤ r) (hc : 0 < C)
    (ticket : swing r (b-a) ≤ p ∨ (Lead u v a b ∧ 1.063086*count r (b-a) ≤ p))
    (w : ℝ) :
    0.14822*(net u C a b+net v C a b-(b-a)) - len (vacant u v w x) a b ≤
      0.00003 + costAt r (b-a) C p := by
  obtain ⟨S,Z,h,h',hs,hz⟩ := offers u v hK J.center w
  have hu' : u.ρ ∈ Icc 0.05 0.5 := by rw [hu]; constructor <;> norm_num
  have hd := count_nn (v.posρ.le.trans hr) (sub_nonneg.mpr J.ab)
  have hf : 0 ≤ p := by
    rcases ticket with hh|⟨_,hh⟩
    · unfold swing at hh; linarith only [hd,hh]
    linarith only [hd,hh]
  apply discount J hu'.2 hv.2 hr hc (hs _ _) (hz _ _) hf
  have hi := (one_div_pos.mpr (mul_pos u.kp hc)).le
  rcases ticket with hh|⟨hl,hh⟩
  · exact (slice_discount hK J hu' hv hr h h' hc).trans (mul_le_mul_of_nonneg_right hh hi)
  apply (strip hK J.toSpan hu' hv hl h h' hc).trans
  rw [← mul_assoc,mul_comm _ 1.063086]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (count_bound J hu'.2 hr) (by norm_num)).trans hh) hi

end StandardMapModerateThreshold.Traverse
