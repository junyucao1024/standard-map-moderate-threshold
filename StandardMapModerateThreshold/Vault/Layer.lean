module

public import StandardMapModerateThreshold.Abel.Shade
public import StandardMapModerateThreshold.Vault.Quotient

/-!
# Sharing detector roots between all subintervals
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Vault

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r s R D B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (len len_union collar collar_meas collar_size zeros zeros_card)

variable {S : Set ℝ} {w : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {c A : ℝ}
variable {F : Track u x} {G : Track v x}
open Turn

variable {Z : ℝ → ℝ} {R Q D : Polynomial ℝ} {e : ℝ}
open Scorecard (rank price)

structure Offer (u v : Arm k B) (x : ℝ) (S : Set ℝ) (Z : ℝ → ℝ) : Prop where
  meas : MeasurableSet S
  mono : Monotone Z
  get : ∀ (F : Track u x) (G : Track v x) {s t : ℝ}, s ≤ t → F.On s t → G.On s t →
    ∃ P Q R, Scorecard.Trio F G P Q R S ∧ price P Q R t-price P Q R s ≤ Z t-Z s

structure Selection (u v : Arm k B) (x w c : ℝ) (S : Set ℝ) (Z : ℝ → ℝ) : Prop where
  meas : MeasurableSet S
  size : ∀ a b, len S a b ≤ quoted u v * (4*margin k)
  mono : Monotone Z
  cap : ∀ a b, Z b-Z a ≤ Vault.cap u v x
  get : ∀ (F : Track u x) (G : Track v x) {a b : ℝ}, a ≤ b → F.On a b → G.On a b →
    ∃ P, TrialSign u v w x (c*(F.dir*G.dir)) P ∧ collar (zeros P) (margin k) ⊆ S ∧
      rank P b-rank P a ≤ Z b-Z a

theorem direction (h : F.Active t) : 0 < F.dir*u.wave t := by
  have he := (abs_le.mp (u.tilt_flux h.bound))
  have hf := u.rate_pos h.bound
  have hh := h.sign
  have hw := h.wave
  rw [le_abs] at hw
  rcases eq_or_eq_neg_of_abs_eq F.unit with hd|hd <;> rw [hd] at hh ⊢ <;>
    rcases hw with hw|hw <;> linarith only [he.1,he.2,hh,hf,hw,mul_le_mul_of_nonneg_right hw hf.le]

theorem select (u v : Arm k B) (hK : K k ≤ 10000) (hx : Centered x) (w : ℝ)
    (hc : |c| ≤ 64) : ∃ S Z, Selection u v x w c S Z := by
  obtain ⟨A,H,hA,hH,hn,he⟩ := common u v hK hx w
  let e := c/K k^3
  let P := level A H e
  let Q := level A H (-e)
  let J := points A H (x-9) (x+9) e (signTest u v)
  refine ⟨collar (zeros P) (margin k) ∪ collar (zeros Q) (margin k),
    index J,(collar_meas _ _).union (collar_meas _ _),?_,index_mono _,
      fun s t => (index_le J s t).trans (points_bound hx hA hH hn e),?_⟩
  · intro a b
    apply (len_union _ _ _ _).trans
    have hd := (margin_pos k).le
    have size (r : ℝ) : len (collar (zeros (level A H r)) (margin k)) a b ≤
        quoted u v * (2*margin k) := by
      apply (collar_size _ hd _ _).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (Nat.cast_le.mpr ((zeros_card _).trans (level_size A H r))).trans
      rw [Nat.cast_max]
      apply max_le hA
      have hi : 0 ≤ exponent u v := add_nonneg u.power_pos.le v.power_pos.le
      exact (Nat.cast_le.mpr hH).trans (by unfold quoted; exact le_add_of_le_of_nonneg (by norm_num) (by positivity))
    exact (add_le_add (size e) (size (-e))).trans_eq (by ring)
  intro F G a b hab hF hG
  have hi : |F.dir*G.dir| = 1 := by rw [abs_mul,F.unit,G.unit,one_mul]
  have hf (z : ℝ) (hz : z ∈ Icc a b) : 0 < F.dir*G.dir*signTest u v z := by
    rw [signTest,mul_mul_mul_comm]
    exact mul_pos (direction (hF _ hz)) (direction (hG _ hz))
  have hm (z : ℝ) (hz : z ∈ Icc a b) : z ∈ Icc (x-9) (x+9) := by
    rw [← patch_eq]; exact (hF _ hz).point
  rcases eq_or_eq_neg_of_abs_eq hi with hd|hd
  · rw [hd,mul_one]
    refine ⟨P,he c hc,subset_union_left,index_step _ _ hab fun z hz hp =>
      points_pos (hm _ hz) ?_ hp⟩
    simpa only [hd,one_mul] using hf _ hz
  rw [hd,mul_neg_one]
  have ht := he (-c) (by rw [abs_neg]; exact hc)
  rw [neg_div] at ht
  refine ⟨Q,ht,subset_union_right,index_step _ _ hab fun z hz hp => points_neg (hm _ hz) ?_ hp⟩
  simpa only [hd,neg_one_mul,neg_pos] using hf _ hz

theorem vacancy (u v : Arm k B) (w x : ℝ) : vacant v u w x ⊆ vacant u v w x := by
  intro t h y hy hh
  obtain ⟨r,s,he,h₁,h₂⟩ := hh
  exact h y hy ⟨s,r,(add_comm ..).trans he,h₂,h₁⟩

theorem Selection.swap (h : Selection u v x w c S Z) : Selection v u x w c S Z := by
  have he : quoted v u = quoted u v := by rw [quoted,quoted,exponent,exponent,add_comm (Arm.power v.ρ)]
  refine ⟨h.meas,by rw [he]; exact h.size,h.mono,?_,?_⟩
  · unfold Vault.cap; rw [he,add_comm (v.phase _ - _)]; exact h.cap
  intro F G a b hab hF hG
  obtain ⟨P,hp,hg⟩ := h.get G F hab hG hF
  rw [mul_comm G.dir] at hp
  exact ⟨P,hp.swap,hg⟩

def tally (X Y Z : ℝ → ℝ) (t : ℝ) :=
  0.0255*X t + 0.0275*Y t + 0.0285*Z t

variable {S₁ S₂ S₃ : Set ℝ} {X Y : ℝ → ℝ}

theorem combine (h₁ : Selection u v x w 4.75 S₁ X) (h₂ : Selection u v x w 7.5 S₂ Y)
    (h₃ : Selection u v x w 21 S₃ Z) (hm : MeasurableSet S)
    (hv : vacant u v w x ⊆ S) (h₁' : S₁ ⊆ S) (h₂' : S₂ ⊆ S) (h₃' : S₃ ⊆ S) :
    Offer u v x S (tally X Y Z) := by
  refine ⟨hm,fun a b h => ?_,?_⟩
  · unfold tally; linarith only [h₁.mono h,h₂.mono h,h₃.mono h]
  intro F G a b hab hF hG
  obtain ⟨P,hp,hp',hP⟩ := h₁.get F G hab hF hG
  obtain ⟨Q,hq,hq',hQ⟩ := h₂.get F G hab hF hG
  obtain ⟨R,hr,hr',hR⟩ := h₃.get F G hab hF hG
  refine ⟨P,Q,R,⟨hm,Scorecard.check (by constructor <;> norm_num) hp hv (hp'.trans h₁'),
    Scorecard.check (by constructor <;> norm_num) hq hv (hq'.trans h₂'),
    Scorecard.check (by constructor <;> norm_num) hr hv (hr'.trans h₃')⟩,?_⟩
  unfold Scorecard.price tally; linarith only [hP,hQ,hR]

theorem offers (u v : Arm k B) (hK : K k ≤ 10000) (hx : Centered x) (w : ℝ) :
    ∃ S Z, Offer u v x S Z ∧ Offer v u x S Z ∧
      (∀ a b, len S a b ≤ len (vacant u v w x) a b + 12*quoted u v*margin k) ∧
      (∀ a b, Z b-Z a ≤ 0.0815*Vault.cap u v x) := by
  obtain ⟨A,X,h₁⟩ := select u v hK hx w (c:=4.75) (by norm_num)
  obtain ⟨B,Y,h₂⟩ := select u v hK hx w (c:=7.5) (by norm_num)
  obtain ⟨D,Z,h₃⟩ := select u v hK hx w (c:=21) (by norm_num)
  let V := vacant u v w x
  let S := V ∪ (A ∪ (B ∪ D))
  have hv : V ⊆ S := subset_union_left
  have hm := (vacant_meas u v w x).union (h₁.meas.union (h₂.meas.union h₃.meas))
  have ha : A ⊆ S := fun _ h => Or.inr (Or.inl h)
  have hb : B ⊆ S := fun _ h => Or.inr (Or.inr (Or.inl h))
  have hd : D ⊆ S := fun _ h => Or.inr (Or.inr (Or.inr h))
  refine ⟨S,tally X Y Z,combine h₁ h₂ h₃ hm hv ha hb hd,combine h₁.swap h₂.swap h₃.swap
    hm ((vacancy ..).trans hv) ha hb hd,?_,?_⟩
  · intro a b
    apply (len_union _ _ _ _).trans
    apply add_le_add le_rfl
    linarith only [len_union A (B ∪ D) a b,len_union B D a b,h₁.size a b,h₂.size a b,h₃.size a b]
  intro a b; unfold tally
  linarith only [h₁.cap a b,h₂.cap a b,h₃.cap a b]

end StandardMapModerateThreshold.Vault

/-!
## One additive deficit for either order of the two speeds
-/

namespace StandardMapModerateThreshold.Vault

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b L s C R D B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (len len_nn)

variable {g W : ℝ → ℝ} {S : Set ℝ} {d w μ : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {A : ℝ}
variable {F : Track u x} {G : Track v x}
open Turn

variable {Z : ℝ → ℝ} {R Q D : Polynomial ℝ}
open Scorecard (Metering rank)

def saved (u : Arm k B) (C : ℝ) := {z : ℝ | 0.125 ≤ |u.wave z|}.indicator (shade u C)
def net (u : Arm k B) (C a b : ℝ) := ∫ z in Ioo a b, saved u C z

theorem saved_pay (u : Arm k B) (hc : 0 < C) : Pay (saved u C) :=
  (shade_pay u hc).ind (isClosed_le continuous_const (wave_cont u).abs).measurableSet

theorem saved_le (u : Arm k B) (hc : 0 < C) (z : ℝ) : saved u C z ≤ shade u C z :=
  indicator_le_self' (fun _ _ => (shade_unit u hc _).1) _

theorem net_le (u : Arm k B) (hc : 0 < C) (hab : a ≤ b) : net u C a b ≤ b-a := by
  have ht := (saved_pay u hc).int_on (μ:=volume) (measure_Ioo_lt_top (a:=a) (b:=b)).ne
  unfold net
  apply (setIntegral_mono_on ht (integrableOn_const measure_Ioo_lt_top.ne)
    measurableSet_Ioo (g:=fun _ => (1:ℝ)) (fun z _ => (saved_le u hc z).trans
      (shade_unit u hc z).2)).trans
  rw [setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_one]

theorem net_off (hs : ∀ z ∈ Ioo a b, |u.wave z| < 0.125) : net u C a b = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  exact indicator_of_notMem (fun h => (hs z hz).not_ge h) _

theorem net_shade (u : Arm k B) (hc : 0 < C) :
    net u C a b ≤ ∫ z in Ioo a b, shade u C z :=
  setIntegral_mono_on ((saved_pay _ hc).int_on measure_Ioo_lt_top.ne)
    ((shade_pay _ hc).int_on measure_Ioo_lt_top.ne) measurableSet_Ioo (fun z _ => saved_le u hc z)

def bill (u v : Arm k B) (C : ℝ) (S : Set ℝ) (Z : ℝ → ℝ) (s t : ℝ) :=
  0.14822*(net u C s t+net v C s t-(t-s)) - len S s t -
    1/(K k*C)*(Z t-Z s) - (0.4075*(fee u C+fee v C))*(t-s)

theorem bill_swap (u v : Arm k B) (C : ℝ) (S : Set ℝ) (Z : ℝ → ℝ) (s t : ℝ) :
    bill u v C S Z s t = bill v u C S Z s t := by
  rw [bill,bill,add_comm (net u ..),add_comm (fee u _)]

theorem bill_tiles (u v : Arm k B) (hc : 0 < C) (hm : MeasurableSet S) (Z : ℝ → ℝ) (a b : ℝ) :
    Tiles (bill u v C S Z) a b := by
  have ht := Tiles.time a b
  have hs : Tiles (fun s t => Z t-Z s) a b := by intro s t z _ _ _ _; dsimp only; ring
  have hi (w : Arm k B) : Tiles (net w C) a b := Tiles.integral ((saved_pay w hc).interval a b)
  exact ((((((hi u).plus (hi v)).minus ht).scale _).minus (Tiles.length hm)).minus
    (hs.scale _)).minus (ht.scale _)

theorem fee_nn (u : Arm k B) (C : ℝ) : 0 ≤ fee u C := by
  have := u.kp; unfold Swing.fee; positivity

theorem off (hc : 0 < C) (h : Monotone Z) (hab : a ≤ b)
    (hs : ∀ z ∈ Ioo a b, |u.wave z| < 0.125) : bill u v C S Z a b ≤ 0 := by
  rw [bill,net_off hs,zero_add]
  have := u.kp
  apply sub_nonpos.mpr
  have he := mul_nonneg (mul_nonneg (show 0 ≤ (0.4075:ℝ) by norm_num)
    (add_nonneg (fee_nn u C) (fee_nn v C))) (sub_nonneg.mpr hab)
  refine le_trans (sub_nonpos.mpr (le_trans (sub_nonpos.mpr ?_)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (h hab))))) he
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr (net_le v hc hab))).trans (len_nn ..)

theorem charge (h : Offer u v x S Z) (H : Metering F G D a b)
    (hc : 0 < C) (hq : Quarter u.phase a b)
    (hW : Z b-Z a + 0.124043*(rank D b-rank D a) ≤ W b-W a + d) :
    bill u v C S W a b ≤ (0.4075+d)*(1/(K k*C)) := by
  have := u.kp
  obtain ⟨P,Q,R,hT,hp⟩ := h.get F G H.ab H.slow.onTrack H.fast.onTrack
  have he := Abel.estimate H hT hc hq
  have hu : Abel.debit P Q R D b-Abel.debit P Q R D a ≤ W b-W a+d := by
    unfold Abel.debit
    linarith only [hp,hW]
  rw [bill]
  linarith only [he,net_le v hc H.ab,net_shade (a:=a) (b:=b) u hc,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/(K k*C) by positivity),
    mul_nonneg (fee_nn v C) (sub_nonneg.mpr H.ab)]

theorem trim (h : Swing.Span x a b) (hm : MeasurableSet S) (hc : 0 < C) (hw : Monotone W)
    (h₁ : Quarter u.phase a b) (h₂ : Quarter v.phase a b) (hd : 0 ≤ d)
    (act : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → Live u s t 0.125 → Live v s t 0.125 →
      bill u v C S W s t ≤ d) : bill u v C S W a b ≤ d := by
  have hh := bill_tiles u v hc hm W a b
  apply hh.live h hd h₁.crest (fun _ _ _ h _ h' => off hc hw h h')
  intro s t ha hst hb hs
  apply (hh.sub ha hb).live (h.sub ha hst hb) hd (h₂.sub ha hb).crest
  · intro y z _ hy _ hn
    rw [bill_swap]; exact off hc hw hy hn
  exact fun _ _ hl hz hr hv => act (ha.trans hl) hz (hr.trans hb) (hs.sub hl hr) hv

def grid (u v : Arm k B) (s t : ℝ) :=
  4*(u.phase t-u.phase s+ (v.phase t-v.phase s))+3

theorem per (h : Swing.Span x a b) (hm : MeasurableSet S) (hc : 0 < C) (hw : Monotone W)
    (hd : 0 ≤ d)
    (step : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → Quarter u.phase s t → Quarter v.phase s t →
      Live u s t 0.125 → Live v s t 0.125 → bill u v C S W s t ≤ d) :
    bill u v C S W a b ≤ grid u v a b*d := by
  classical
  obtain ⟨A,hA,ha⟩ := quarters (h.curve u)
  obtain ⟨B,hB,hb⟩ := quarters (h.curve v)
  have he : ((A ∪ B : Finset ℝ).card:ℝ)+1 ≤ grid u v a b := by
    have hi := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le A B)
    rw [Nat.cast_add] at hi
    unfold grid; linarith only [hi,hA,hB]
  have ht := (bill_tiles u v hc hm W a b).per (L:=0) h.ab _ hd he
  simp only [zero_mul,add_zero] at ht
  apply ht
  intro s t hs hst ht hn
  have hj := ha hs hst ht fun z hz h => hn z hz (Finset.mem_union.mpr (Or.inl h))
  have hl := hb hs hst ht fun z hz h => hn z hz (Finset.mem_union.mpr (Or.inr h))
  apply trim (h.sub hs hst ht) hm hc hw hj hl hd
  exact fun _ _ hy hl' hz => step (hs.trans hy) hl' (hz.trans ht) (hj.sub hy hz) (hl.sub hy hz)

end StandardMapModerateThreshold.Vault

/-!
## Ordering a pair of speed polynomials
-/

namespace StandardMapModerateThreshold.Vault

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b L s C B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (zeros zeros_card zero_mem)

variable {g : ℝ → ℝ} {S : Set ℝ} {d q : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {A : ℝ}
variable {F : Track u x} {G : Track v x}
open Turn

variable {Z : ℝ → ℝ} {Q : Polynomial ℝ}
open Scorecard (Metering rank rank_mono)

def compareAt (U : Fit u x) (V : Fit v x) (q : ℝ) :=
  U.poly^2 - Polynomial.C (q^2)*V.poly^2

theorem size (U : Fit u x) (V : Fit v x) (q : ℝ) (hu : Twist.degree u.ρ ≤ d)
    (hv : Twist.degree v.ρ ≤ d) : ((compareAt U V q).natDegree:ℝ) ≤ 2*d := by
  apply (Nat.cast_le.mpr (Polynomial.natDegree_sub_le _ _)).trans
  rw [Nat.cast_max]
  apply max_le
  · apply (Nat.cast_le.mpr Polynomial.natDegree_pow_le).trans
    push_cast; exact mul_le_mul_of_nonneg_left (U.deg.trans hu) (by norm_num)
  apply (Nat.cast_le.mpr ((Polynomial.natDegree_C_mul_le _ _).trans
    Polynomial.natDegree_pow_le)).trans
  push_cast; exact mul_le_mul_of_nonneg_left (V.deg.trans hv) (by norm_num)

def Plotted (U : Fit u x) := U.proxy = U.poly.eval

theorem comparison (hF : Plotted F.toFit) (hG : Plotted G.toFit) (hs : Window F a b) (ht : Window G a b)
    (hz : z ∈ Icc a b) (hq : 0 < q) :
    (0 < (compareAt F.toFit G.toFit q).eval z ↔ q*G.g z < F.g z) ∧
    ((compareAt F.toFit G.toFit q).eval z < 0 ↔ F.g z < q*G.g z) := by
  have he := (abs_of_pos (hs.onTrack _ hz).pos).symm.trans (F.abs_g hF z)
  have hv := (abs_of_pos (ht.onTrack _ hz).pos).symm.trans (G.abs_g hG z)
  rw [he,hv,mul_left_comm q,compareAt,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_pow,sub_pos,sub_neg,
    mul_lt_mul_iff_right₀ u.kp,mul_lt_mul_iff_right₀ u.kp,← mul_pow]
  have hu := mul_nonneg hq.le (abs_nonneg (G.poly.eval z))
  have hw := abs_nonneg (F.poly.eval z)
  have h₁ := sq_lt_sq₀ hu hw
  have h₂ := sq_lt_sq₀ hw hu
  rw [mul_pow,sq_abs,sq_abs] at h₁ h₂
  rw [mul_pow]
  exact ⟨h₁,h₂⟩

theorem metered (hF : Plotted F.toFit) (hG : Plotted G.toFit) (h : Pair F G a b) : Metering F G (compareAt F.toFit G.toFit 0.917) a b :=
  ⟨h,fun _ hz => (comparison hF hG h.slow h.fast hz (by norm_num)).1,
    fun _ hz => (comparison hF hG h.slow h.fast hz (by norm_num)).2⟩

theorem polarity (P : Polynomial ℝ) (hn : ∀ z ∈ Ioo a b, z ∉ zeros P) :
    (∀ z ∈ Icc a b, P.eval z ≤ 0) ∨ (∀ z ∈ Icc a b, 0 ≤ P.eval z) := by
  by_contra! h
  obtain ⟨⟨s,hs,h₁⟩,t,ht,h₂⟩ := h
  have hp : P ≠ 0 := by intro hp; simp [hp] at h₁
  rcases le_total s t with hh|hh
  · obtain ⟨z,hz,h₃⟩ := intermediate_value_Ioo' hh P.continuous.continuousOn
      (show (0:ℝ) ∈ _ from ⟨h₂,h₁⟩)
    exact hn z (Ioo_subset_Ioo hs.1 ht.2 hz) ((zero_mem hp).mpr h₃)
  obtain ⟨z,hz,h₃⟩ := intermediate_value_Ioo hh P.continuous.continuousOn
    (show (0:ℝ) ∈ _ from ⟨h₂,h₁⟩)
  exact hn z (Ioo_subset_Ioo ht.1 hs.2 hz) ((zero_mem hp).mpr h₃)

theorem ordered (hF : Plotted F.toFit) (hG : Plotted G.toFit) (hs : Window F a b) (ht : Window G a b)
    (hn : ∀ z ∈ Ioo a b, z ∉ zeros (compareAt F.toFit G.toFit 1)) : Pair F G a b ∨ Pair G F a b := by
  have hm := fun z hz => comparison hF hG hs ht (z:=z) hz zero_lt_one
  simp only [one_mul] at hm
  rcases polarity _ hn with h|h
  · exact Or.inl ⟨hs,ht,fun z hz => le_of_not_gt (fun he => (h z hz).not_gt ((hm _ hz).1.mpr he))⟩
  exact Or.inr ⟨ht,hs,fun z hz => le_of_not_gt (fun he => (h z hz).not_gt ((hm _ hz).2.mpr he))⟩

theorem choose_window (U : Fit u x) (h : Swing.Span x a b)
    (hu : u.ρ ∈ Icc 0.05 0.5) (hl : Live u a b 0.125) :
    ∃ F : Track u x, F.toFit = U ∧ Window F a b := by
  obtain ⟨d,hd,hF⟩ := picked h (u:=u) (fun z hz => (show (0.12:ℝ) ≤ 0.125 by norm_num).trans
    (hl _ hz)) U
  exact ⟨⟨U,d,hd⟩,rfl,h.ab,hF,hu,hl⟩

def levies (Z : ℝ → ℝ) (U : Fit u x) (V : Fit v x) (z : ℝ) :=
  Z z + 0.124043*(rank (compareAt U V 0.917) z+rank (compareAt V U 0.917) z)

theorem levies_mono (h : Monotone Z) (U : Fit u x) (V : Fit v x) : Monotone (levies Z U V) := by
  intro s t hst
  exact add_le_add (h hst) (mul_le_mul_of_nonneg_left
    (add_le_add (rank_mono _ hst) (rank_mono _ hst)) (by norm_num))

theorem local_bound (h : Offer u v x S Z) (h' : Offer v u x S Z) (J : Swing.Span x a b)
    (U : Fit u x) (V : Fit v x) (hU₀ : Plotted U) (hV₀ : Plotted V)
    (hu : u.ρ ∈ Icc 0.05 0.5) (hv : v.ρ ∈ Icc 0.05 0.5)
    (h₁ : Quarter u.phase a b) (h₂ : Quarter v.phase a b)
    (hn : ∀ z ∈ Ioo a b, z ∉ zeros (compareAt U V 1))
    (hf : Live u a b 0.125) (hg : Live v a b 0.125) (hc : 0 < C) :
    bill u v C S (levies Z U V) a b ≤ 0.4075*(1/(K k*C)) := by
  obtain ⟨F,rfl,hs⟩ := choose_window U J hu hf
  obtain ⟨G,rfl,ht⟩ := choose_window V J hv hg
  rw [← add_zero 0.4075]
  rcases ordered hU₀ hV₀ hs ht hn with ho|ho
  · apply charge h (metered hU₀ hV₀ ho) hc h₁
    unfold levies
    linarith only [rank_mono (compareAt G.toFit F.toFit 0.917) J.ab]
  rw [bill_swap]
  apply charge h' (metered hV₀ hU₀ ho) hc h₂
  unfold levies
  linarith only [rank_mono (compareAt F.toFit G.toFit 0.917) J.ab]

theorem slice (h : Offer u v x S Z) (h' : Offer v u x S Z) (J : Swing.Span x a b)
    (U : Fit u x) (V : Fit v x) (hU₀ : Plotted U) (hV₀ : Plotted V)
    (hu : u.ρ ∈ Icc 0.05 0.5) (hv : v.ρ ∈ Icc 0.05 0.5)
    (hc : 0 < C) (hU : Twist.degree u.ρ ≤ d) (hV : Twist.degree v.ρ ≤ d) :
    bill u v C S (levies Z U V) a b ≤
      (2*d + grid u v a b)*(0.4075*(1/(K k*C))) := by
  classical
  let A := zeros (compareAt U V 1)
  obtain ⟨P,hP,ha⟩ := quarters (J.curve u)
  obtain ⟨Q,hQ,hb⟩ := quarters (J.curve v)
  have hm := size U V 1 hU hV
  have hA : (A.card:ℝ) ≤ 2*d := (Nat.cast_le.mpr (zeros_card _)).trans hm
  have he : ((A ∪ (P ∪ Q) : Finset ℝ).card:ℝ)+1 ≤ 2*d + grid u v a b := by
    have hi := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le A (P ∪ Q))
    have hj := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le P Q)
    rw [Nat.cast_add] at hi hj
    unfold grid; linarith only [hi,hj,hA,hP,hQ]
  have := u.kp
  have hp : 0 ≤ 0.4075*(1/(K k*C)) := by positivity
  have ht := (bill_tiles u v hc h.meas (levies Z U V) a b).per (L:=0) J.ab _ hp he
  simp only [zero_mul,add_zero] at ht
  apply ht
  intro s t hs hst ht hn
  simp only [Finset.mem_union,not_or] at hn
  have hj := ha hs hst ht fun z hz => (hn z hz).2.1
  have hl := hb hs hst ht fun z hz => (hn z hz).2.2
  apply trim (J.sub hs hst ht) h.meas hc (levies_mono h.mono U V) hj hl hp
  intro y z hy hyz hz h₁ h₂
  exact local_bound h h' (J.sub (hs.trans hy) hyz (hz.trans ht)) U V hU₀ hV₀ hu hv (hj.sub hy hz)
    (hl.sub hy hz) (fun z hz' => (hn z (Ioo_subset_Ioo hy hz hz')).1) h₁ h₂ hc

end StandardMapModerateThreshold.Vault

/-!
## Average loss from a clipped speed with a hard guard
-/

namespace StandardMapModerateThreshold.Vault

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z a b r C B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (cosine len_integral thin thin_meas)

variable {S : Set ℝ} {d p q m w μ : ℝ}
variable {u : Arm k B}

open Turn

def veil (r y : ℝ) (z : ℝ) :=
  (r-0.00131)/y * mask (thin r) z +
    (1-(r-0.00131)/y)*Clip.drop r (y-(r-0.00131)) z

theorem veil_unit (hr : 0.00131 ≤ r) (hy : r-0.00131 < y) :
    (r-0.00131)/y ∈ Icc (0:ℝ) 1 := by
  have hh := (sub_nonneg.mpr hr).trans_lt hy
  exact ⟨div_nonneg (sub_nonneg.mpr hr) hh.le,div_le_one_of_le₀ hy.le hh.le⟩

theorem veil_pay (hr : 0.00131 ≤ r) (hy : r-0.00131 < y) : Pay (veil r y) :=
  let hu := veil_unit hr hy
  ((pay_const hu.1).mul (mask_pay (thin_meas _))).add
    ((pay_const (sub_nonneg.mpr hu.2)).mul (Clip.drop_pay r (sub_pos.mpr hy)))

theorem veil_mass (hr : 0.00131 ≤ r) (hy : r-0.00131 < y) (hw : Width r w)
    (hp : Width ((r+y+0.00131)/2) p) (hq : Width (0.00131+y) q)
    (hm : (r-0.00131)/y*w + (1-(r-0.00131)/y)*((w+2*p+q)/4) ≤ μ)
    (hd : ∀ z ∈ Icc 0 μ, 0.5*z*(1-z) ≤ d) : Mass (veil r y) μ d := by
  have hu := veil_unit hr hy
  have hh := sub_nonneg.mpr hu.2
  apply mass_of_mean (a:=0) (veil_pay hr hy) _ _ (by norm_num) _ hd
  · intro z
    exact (add_le_add (mul_le_of_le_one_right hu.1 (mask_bound _ _))
      (mul_le_of_le_one_right hh (Clip.drop_unit r (sub_pos.mpr hy) z).2)).trans_eq (by ring)
  · intro z
    have he := (Oscillation.thin_period r).ind z
    rw [veil,veil,Clip.drop_period _ _ z,show mask (thin r) (z+0.5) = mask (thin r) z from he]
  rw [zero_add]
  have hi := (mask_pay (thin_meas r)).int_on (μ:=volume) (S:=Ioo 0 0.5) measure_Ioo_lt_top.ne
  have hj := (Clip.drop_pay r (sub_pos.mpr hy)).int_on (μ:=volume) (S:=Ioo 0 0.5) measure_Ioo_lt_top.ne
  have h₁ : (∫ z in Ioo 0 0.5, mask (thin r) z) ≤ w*0.5 := by
    rw [mask,← len_integral (thin_meas _)]
    exact hw.length
  rw [show (r+y+0.00131)/2 = r+(y-(r-0.00131))*0.5 by ring] at hp
  rw [show 0.00131+y = r+(y-(r-0.00131)) by ring] at hq
  have h₂ := Clip.drop_mean r hw (sub_pos.mpr hy) hp hq le_rfl
  unfold veil
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [hm,mul_le_mul_of_nonneg_left h₁ hu.1,mul_le_mul_of_nonneg_left h₂ hh]

theorem veil_cut (hr : 0.00131 ≤ r) (hy : r-0.00131 < y) (z : ℝ) :
    (|cosine z| ≤ r → 1 ≤ veil r y z) ∧
    1-veil r y z ≤ 1-Ripple.drop y z := by
  have hu := veil_unit hr hy
  have hp := (sub_nonneg.mpr hr).trans_lt hy
  by_cases he : |cosine z| ≤ r
  · have hv : veil r y z = 1 := by
      rw [veil,mask_in (show z ∈ thin r from he),Clip.drop,max_eq_left (sub_nonpos.mpr he),
        zero_div,min_eq_right zero_le_one]
      ring
    rw [hv,sub_self]
    exact ⟨fun _ => le_rfl,sub_nonneg.mpr (Clip.drop_unit 0.00131 hp z).2⟩
  have hx := le_of_not_ge he
  refine ⟨fun h => (he h).elim,?_⟩
  rw [veil,mask_out (show z ∉ thin r from he),mul_zero,zero_add,Clip.drop,Ripple.drop,
    max_eq_right (sub_nonneg.mpr hx),max_eq_right (sub_nonneg.mpr (hr.trans hx)),sub_sub_cancel]
  have hl := sub_nonneg.mpr hu.2
  have hv := sub_pos.mpr hy
  apply le_min
  · exact sub_le_self _ (mul_nonneg hl (sub_nonneg.mpr (min_le_left _ _)))
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (min_le_right _ _) _) hl) _)
  exact le_of_eq (by field_simp; ring)

theorem veil_estimate (J : Swing.Span x a b) (hc : 0 < C) (hm : 0 < m)
    (hf : ∀ z ∈ Icc a b, m ≤ u.rate z) (hy : C ≤ m*y)
    (hr : 0.125 ≤ r) (hy' : r-0.00131 < y) (hD : Mass (veil r y) μ d) :
    b-a-net u C a b ≤ μ*(b-a)+d*(1/m+0.047*u.ρ^2/m^2*(b-a)/2) := by
  have hi := (saved_pay u hc).int_on (μ:=volume) (S:=Ioo a b) measure_Ioo_lt_top.ne
  have hp : Measurable u.phase := (continuous_iff_continuousAt.mpr fun z =>
    (u.phase_deriv z).hasDerivAt.continuousAt).measurable
  have hj := (hD.1.comp hp).int_on (μ:=volume) (S:=Ioo a b) measure_Ioo_lt_top.ne
  have he (z : ℝ) (hz : z ∈ Ioo a b) : 1 - saved u C z ≤ veil r y (u.phase z) := by
    have ht := Ioo_subset_Icc_self hz
    have hh := veil_cut (by linarith only [hr]) hy' (u.phase z)
    by_cases hl : 0.125 ≤ |u.wave z|
    · rw [saved,indicator_of_mem (show z ∈ {z : ℝ | 0.125 ≤ |u.wave z|} from hl)]
      linarith only [hh.2,clipped (J.bound ht) hm hc hy (hf _ ht)]
    exact (sub_le_self _ ((saved_pay u hc).nn _)).trans (hh.1 ((le_of_not_ge hl).trans hr))
  apply le_trans _ (hD.total (J.curve u) (J.cost u hm hf))
  have hh := setIntegral_mono_on
    ((integrableOn_const measure_Ioo_lt_top.ne).sub hi) hj measurableSet_Ioo he
  simp only [Pi.sub_apply,Function.comp_apply] at hh
  rw [integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hi,setIntegral_const,
    volume_real_Ioo,max_eq_left (sub_nonneg.mpr J.ab),smul_eq_mul,mul_one] at hh
  exact hh

end StandardMapModerateThreshold.Vault
