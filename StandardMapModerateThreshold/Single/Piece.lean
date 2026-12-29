module

public import StandardMapModerateThreshold.Single.Half
public import StandardMapModerateThreshold.Traverse.Discount

/-!
# Trimming two wave guards and counting quarter turns
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Single

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b r L s C B : ℝ}

open Beam Ripple Swing Twist
open Oscillation (len len_union len_nn collar collar_meas collar_size zeros zeros_card cos_cuts)

variable {g f : ℝ → ℝ} {S T : Set ℝ} {w E : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {A : ℝ}
variable {F : Track u x} {G : Track v x}
open Turn
open Vault
open Traverse (Accurate speed_eq)
open Scorecard (Check)

def debt (v : Arm k B) (C : ℝ) (S : Set ℝ) (P : Polynomial ℝ) (a b : ℝ) :=
  0.16299*net v C a b - len S a b - 1/(K k*C)*(cost P b-cost P a) -
    (0.2445*fee v C)*(b-a)

def debit (u v : Arm k B) (C : ℝ) (S : Set ℝ) (P : Polynomial ℝ) (r a b : ℝ) :=
  debt v C S P a b - 0.16299*len (Swing.edge u r) a b

theorem debt_tiles (v : Arm k B) (hc : 0 < C) (hm : MeasurableSet S) (P : Polynomial ℝ)
    (a b : ℝ) : Tiles (debt v C S P) a b := by
  have hi : Tiles (net v C) a b := Tiles.integral ((saved_pay v hc).interval a b)
  have he : Tiles (fun s t => cost P t-cost P s) a b := by intro s t z _ _ _ _; dsimp only; ring
  exact (((hi.scale _).minus (Tiles.length hm)).minus (he.scale _)).minus ((Tiles.time a b).scale _)

theorem debit_tiles (u v : Arm k B) (hc : 0 < C) (hm : MeasurableSet S) (P : Polynomial ℝ)
    (r a b : ℝ) : Tiles (debit u v C S P r) a b :=
  (debt_tiles v hc hm P a b).minus ((Tiles.length (Swing.edge_meas _ _)).scale _)

theorem debit_le (u v : Arm k B) (hc : 0 < C) (S : Set ℝ) (P : Polynomial ℝ)
    (r : ℝ) (hab : a ≤ b) :
    debit u v C S P r a b ≤ 0.16299*(net v C a b-len (Swing.edge u r) a b) := by
  have := v.kp
  have hm := mul_nonneg (by positivity : 0 ≤ 1/(K k*C)) (sub_nonneg.mpr (cost_mono P hab))
  unfold debit debt
  linarith only [hm,len_nn S a b,mul_nonneg (fee_nn v C) (sub_nonneg.mpr hab)]

structure Rule (u v : Arm k B) (x w : ℝ) (S : Set ℝ) (P : Polynomial ℝ) : Prop where
  meas : MeasurableSet S
  check : ∀ (F : Track v x) (G : Track u x), Check F G P S 0
  first : u.ρ = 0.5
  second : v.ρ ∈ Icc 0.05 0.5

def Steep (u v : Arm k B) (r a b : ℝ) :=
  ∀ z ∈ Icc a b, r ≤ |u.wave z| → |v.flux z| ≤ 0.74*|u.flux z|

theorem rising (hK : K k ≤ 10000) (J : Swing.Span x a b)
    (h : Rule u v x w S P) (hq : Quarter v.phase a b) (hc : 0 < C) (hr : 0.125 ≤ r)
    (he : Steep u v r a b) (hl : Live u a b r) (hh : Live v a b 0.125) :
    debit u v C S P r a b ≤ 0.2445*(1/(K k*C)) := by
  obtain ⟨F,hF,H⟩ := choose_window (Fit.direct v J.center hK) J h.second hh
  obtain ⟨G,hG,H'⟩ := choose_window (Fit.direct u J.center hK) J
    (by rw [h.first]; constructor <;> norm_num) (fun z hz => hr.trans (hl _ hz))
  have hf : Accurate F := by unfold Accurate; rw [hF]; rfl
  have hg : Accurate G := by unfold Accurate; rw [hG]; rfl
  have hlo (z : ℝ) (hz : z ∈ Icc a b) : F.g z ≤ 0.74*G.g z := by
    rw [speed_eq hf (H.onTrack _ hz),speed_eq hg (H'.onTrack _ hz),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he z hz (hl _ hz)) u.kp.le
  have hj : Pair F G a b := ⟨H,H',fun z hz => (hlo _ hz).trans
    (mul_le_of_le_one_left (H'.onTrack _ hz).pos.le (by norm_num))⟩
  have ha := estimate hj (h.check F G) h.meas hlo hc hq
  unfold debit debt
  linarith only [ha,net_shade (a:=a) (b:=b) v hc,len_nn (Swing.edge u r) a b]

theorem trimmed (hK : K k ≤ 10000) (J : Swing.Span x a b)
    (h : Rule u v x w S P) (hp : Crest u.phase a b) (hq : Quarter v.phase a b)
    (hc : 0 < C) (hr : 0.125 ≤ r) (he : Steep u v r a b) :
    debit u v C S P r a b ≤ 0.2445*(1/(K k*C)) := by
  have hh := debit_tiles u v hc h.meas P r a b
  have := u.kp
  have h₀ : 0 ≤ 0.2445*(1/(K k*C)) := by positivity
  apply hh.live (r:=r) J h₀ hp
  · intro s t _ hst _ hz
    apply (debit_le u v hc S P r hst).trans
    have hi : Ioo s t ∩ Swing.edge u r = Ioo s t := inter_eq_self_of_subset_left
      (fun z h => (hz z h).le)
    rw [len,hi,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hst)]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (net_le v hc hst))
  intro s t hs hst ht hl
  apply (hh.sub hs ht).live (r:=0.125) (J.sub hs hst ht) h₀ (hq.sub hs ht).crest
  · intro a b _ hab _ hz
    apply (debit_le u v hc S P r hab).trans
    rw [net_off hz]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (len_nn ..))
  intro y z hy hyz hz h'
  have h₁ := hs.trans hy
  have h₂ := hz.trans ht
  exact rising hK (J.sub h₁ hyz h₂) h (hq.sub h₁ h₂) hc hr
    (fun t ht => he t (Icc_subset_Icc h₁ h₂ ht)) (hl.sub hy hz) h'

def owed (u v : Arm k B) (C : ℝ) (S : Set ℝ) (P : Polynomial ℝ) (a b : ℝ) :=
  debt v C S P a b -
    (2*(u.phase b-u.phase a)+4*(v.phase b-v.phase a))*(0.2445*(1/(K k*C)))

theorem owed_tiles (u v : Arm k B) (hc : 0 < C) (hm : MeasurableSet S) (P : Polynomial ℝ)
    (a b : ℝ) : Tiles (owed u v C S P) a b := by
  have h (f : ℝ → ℝ) : Tiles (fun s t => f t-f s) a b := by intro s t z _ _ _ _; dsimp only; ring
  have ht := (((h u.phase).scale 2).plus ((h v.phase).scale 4)).scale (0.2445*(1/(K k*C)))
  intro s t z hs hz hz' ht'
  have hh := ht hs hz hz' ht'
  dsimp only at hh
  unfold owed
  rw [debt_tiles v hc hm P a b hs hz hz' ht']
  linarith only [hh]

theorem piece (hK : K k ≤ 10000) (J : Swing.Span x a b)
    (h : Rule u v x w S P) (hc : 0 < C) (hr : 0.125 ≤ r)
    (he : Steep u v r a b) (hh : len (Swing.edge u r) a b ≤ E) :
    owed u v C S P a b ≤ 0.16299*E + 3*(0.2445*(1/(K k*C))) := by
  classical
  have := u.kp
  obtain ⟨A,hA,ha⟩ := cos_cuts (J.curve u)
  obtain ⟨B,hB,hb⟩ := quarters (J.curve v)
  have hi : ((A ∪ B : Finset ℝ).card:ℝ)+1 ≤
      (2*(u.phase b-u.phase a)+4*(v.phase b-v.phase a))+3 := by
    have h' := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le A B)
    rw [Nat.cast_add] at h'
    linarith only [h',hA,hB]
  have ht := (debit_tiles u v hc h.meas P r a b).per (L:=0) J.ab _
    (by positivity : 0 ≤ 0.2445*(1/(K k*C))) hi
  simp only [zero_mul,add_zero] at ht
  have hj := ht (by
    intro s t hs hst ht hn
    have hl := hb hs hst ht fun z hz h => hn z hz (Finset.mem_union.mpr (Or.inr h))
    have hp := crest_of_no_zero ((J.curve u).sub hs ht hst)
      (fun z hz he => hn z hz (Finset.mem_union.mpr (Or.inl (ha z (Ioo_subset_Ioo hs ht hz) he))))
    exact trimmed hK (J.sub hs hst ht) h hp hl hc hr
      (fun z hz => he z (Icc_subset_Icc hs ht hz)))
  unfold debit at hj
  unfold owed
  linarith only [hj,hh]

theorem detector (u v : Arm k B) (hK : K k ≤ 10000) (hx : Centered x)
    (hu : u.ρ = 0.5) (hv : v.ρ ∈ Icc 0.05 0.5) (w : ℝ) :
    ∃ S P, Rule u v x w S P ∧ (P.natDegree:ℝ) ≤ quoted u v ∧
      ∀ a b, len S a b ≤ len (vacant u v w x) a b + 0.00003 := by
  obtain ⟨P,H,hP,_,_,hh⟩ := common u v hK hx w
  have he := hh 0 (by norm_num)
  simp only [zero_div,Vault.level,map_zero,zero_mul,add_zero] at he
  let T := collar (zeros P) (margin k)
  refine ⟨vacant u v w x ∪ T,P,⟨(vacant_meas ..).union (collar_meas _ _),?_,hu,hv⟩,hP,?_⟩
  · intro F G
    apply Scorecard.check (by constructor <;> norm_num) _ ((vacancy ..).trans subset_union_left)
      subset_union_right
    rw [zero_mul]; exact he.swap
  intro a b
  apply (len_union _ _ _ _).trans
  apply add_le_add le_rfl
  apply (collar_size (zeros P) (margin_pos k).le _ _).trans
  apply le_trans _ (Traverse.collar_cost hu.le hv.2)
  have hi := (Nat.cast_le.mpr (zeros_card P)).trans hP
  linarith only [mul_le_mul_of_nonneg_right hi (margin_pos k).le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (zeros P).card) (margin_pos k).le]

end StandardMapModerateThreshold.Single
