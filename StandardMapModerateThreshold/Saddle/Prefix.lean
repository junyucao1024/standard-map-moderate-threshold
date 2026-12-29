module

public import StandardMapModerateThreshold.Saddle.Dual
public import StandardMapModerateThreshold.High.Terminal

/-!
# Segments between successive arrivals with no backward failure
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {ρ Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g u : ℤ → ℝ}
variable {i j : ℕ} {a t L : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {v i e : ℤ}

structure Arm (Λ : ℝ) (d : ℤ → ℤ → ℝ) (w y z p q u g : ℤ → ℝ) (L a e : ℤ) : Prop
    extends Regular Λ d w y z p q where
  funds : Refund d w p u
  nn : ∀ i, 0 ≤ g i
  start : L ≤ a
  stop : a < e
  pay : ∀ {i j : ℤ}, a < i → i ≤ j → j ≤ e →
    (∀ t, i ≤ t → t < j → bad d w L t) →
    seg (steps d) i j ≤ 396 + seg g i j

theorem bad_iff (hd : Path Λ d) :
    bad d w L t ↔ ∃ i, i < t ∧ (L ≤ i ∨ t ≤ i+1024) ∧
      d i t ≤ 0.601*Balance.bill d w i t := by
  constructor
  · rintro ⟨j,hj,hj',hh⟩
    rw [flipPath,neg_neg,hd.symm,bill_rev hd,neg_neg] at hh
    exact ⟨_,by omega,by omega,hh⟩
  rintro ⟨i,hi,hj,ht⟩
  refine ⟨(t-i).toNat,by omega,by omega,?_⟩
  rw [flipPath,neg_neg,hd.symm,bill_rev hd,neg_neg,show -(-t+↑(t-i).toNat)=i by omega]
  exact ht

theorem strong (hd : Path Λ d) (hi : i < t) (hi' : L ≤ i ∨ t ≤ i+1024)
    (ht : ¬bad d w L t) : 0.601*Balance.bill d w i t < d i t :=
  lt_of_not_ge fun h => ht ((bad_iff hd).mpr ⟨i,hi,hi',h⟩)

theorem floor_back (hd : Path Λ d) (hi : i < t) (hi' : L ≤ i ∨ t ≤ i+1024)
    (ht : ¬bad d w L t) : 0.4543*((t:ℝ)-i) ≤ d i t := by
  have hh : (i:ℝ) < t := by exact_mod_cast hi
  linarith only [hh,bill_floor d w i t,strong hd hi hi' ht]

theorem drift (hd : Path Λ d) (hw : Budget d w 0.756) (hl : L ≤ a)
    (hv : a ≤ v) (ht : v < t) (hn : ¬bad d w L t) :
    0.501*seg (steps d) v t - 3 ≤ d a t - d a v := by
  have hh := mix_floor hw hd
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (hh.covers v t)
    (by norm_num : (0:ℝ) ≤ 0.501)) _) ?_
  apply hd.drift_rows hh (by norm_num) hv ht.le (ρ := 0.601)
    (by norm_num) (by norm_num) (by norm_num)
  intro i hi hi'
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans
    (strong hd (hi'.trans_lt ht) (Or.inl (hl.trans hi)) hn).le

theorem Arm.segment (h : Arm Λ d w y z p q u g L a e) (hv : a ≤ v) (ht : v < t) (he : t ≤ e)
    (hn : ¬bad d w L t) (hb : ∀ i, v < i → i < t → bad d w L i) :
    excess d a t - excess d a v ≤ seg g v t + 202 ∧
    excess d a t - excess d a v ≤ seg g v t + (400 - 0.501 * seg (steps d) v t) := by
  have hp := h.pay (by omega : a < v+1) (by omega) he (fun _ hi => hb _ (by omega))
  have hh := seg_cons (steps d) ht
  have hu := seg_mono h.nn (by omega : v ≤ v+1) (le_refl t)
  have hg := drift h.path h.rows h.start hv ht hn
  have hs := h.path.unit.ceiling v
  unfold excess
  rw [← seg_join _ hv ht.le]
  constructor
  · linarith only [hh,hp,hu,hg,hs,seg_nn h.nn v t]
  linarith only [hh,hp,hu,hg,hs]

end StandardMapModerateThreshold.Saddle

/-!
## A single translation for disjoint charges next to short returns
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g u : ℤ → ℝ}
variable {i j : ℕ} {a t s r L R : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {v i e : ℤ} {D : ℝ}
open High (fee_at windowFee)

theorem small (h : 7 < Λ) (hj : 494 ≤ j) : threshold Λ 494 j ≤ 0.00812*j := by
  have hh : (494:ℝ) ≤ j := by exact_mod_cast hj
  have ht := log_le_sub_one_of_pos (show 0 < (j:ℝ)/494 by positivity)
  rw [threshold]
  push_cast
  rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith only [h] : 0 < Λ)]
  exact (ht.trans (by linarith only [hh] : (j:ℝ)/494-1 ≤ (0.00812*j-4)*7)).trans
    (mul_le_mul_of_nonneg_left h.le (by linarith only [hh] : 0 ≤ 0.00812*(j:ℝ)-4))

theorem spread (hd : Path Λ d) (ha : L ≤ s ∨ i ≤ s+987)
    (hi : v < i) (hv : ¬bad d w L v) (he : d s i ≤ 0.00812*((i:ℝ)-s)) :
    0.305*((i:ℝ)-s) ≤ (i:ℝ)-v := by
  rcases le_or_gt v s with h|h
  · have hm : (v:ℝ) ≤ s := by exact_mod_cast h
    have hn : (v:ℝ) < i := by exact_mod_cast hi
    linarith only [hm,hn]
  have hh := hd.tri s i v
  rw [hd.symm i v] at hh
  linarith only [hh,hd.gap hi.le,he,floor_back hd h (by omega) hv,
    show (v:ℝ) < i by exact_mod_cast hi]

theorem post (hd : Path Λ d) (hs : s+494 ≤ i) (ha : L ≤ s)
    (hv : v ≤ i) (hi : i ≤ t) (ht : ¬bad d w L t) (he : d s i ≤ 0.00812*((i:ℝ)-s)) :
    i ≤ t-401 ∧ 0.813*((i:ℝ)-s) ≤ seg (steps d) v t := by
  have hst := (lt_add_of_pos_right _ (by decide : (0:ℤ) < 494)).trans_le (hs.trans hi)
  have hh := floor_back hd hst (.inl ha) ht
  have hm := hd.tri s i t
  have hn : (s:ℝ)+494 ≤ i := by exact_mod_cast hs
  constructor
  · suffices (i:ℝ)+401 ≤ t by
      exact le_sub_iff_add_le.mpr (by exact_mod_cast this)
    linarith only [hh,hm,he,hd.gap hi,hn]
  have hu := hd.unit.upper hi
  have hl : 0.813*((i:ℝ)-s) ≤ seg (steps d) i t := by
    linarith only [hn,hh,hm,he,hd.across hi,hu]
  exact hl.trans (seg_mono hd.unit.floor hv le_rfl)

def cash (u p : ℤ → ℝ) (i : ℤ) := u i + 515*p i

theorem cash_nn (h : Regular Λ d w y z p q) (hf : Refund d w p u) (i : ℤ) :
    0 ≤ cash u p i := add_nonneg (hf.nn i) (mul_nonneg (by norm_num) (h.ppos i))

/-- The backward cut can move inside the last 401 dates. This lets us
charge the first interval and the subsequent marked intervals disjointly. -/
def pending (d : ℤ → ℤ → ℝ) (r v : ℤ) := 0.499 * seg (steps d) r v

theorem pending_nn (hd : Path Λ d) (r v : ℤ) : 0 ≤ pending d r v :=
  mul_nonneg (by norm_num) (seg_nn hd.unit.floor r v)

private theorem close_cost {D R M W Q L : ℝ}
    (hl : 494 ≤ L) (hd : D ≤ 202)
    (h₁ : 0.601*R ≤ M + 0.00812*L)
    (h₂ : R + M ≤ W) (h₃ : 0.756*L ≤ W)
    (h₄ : 5.585*(W-0.00812*L-0.0323*L-39.5) ≤ W + 0.377*L + 556 + Q) :
    D + 0.499*R ≤ Q := by
  linarith only [hl,hd,h₁,h₂,h₃,h₄]

private theorem far_cost {D R M T Q L U W : ℝ}
    (h₁ : D ≤ 400 - 0.501*(M+0.813*L))
    (h₂ : 0.4543*(U+401) ≤ M + 0.00812*L)
    (h₃ : T + 0.501*R - 3 ≤ M + 0.00812*L)
    (h₄ : T ≤ U) (h₅ : M ≤ L-(U+401))
    (h₆ : 0.756*(L-U) ≤ W)
    (h₇ : 5.585*(W-T-0.00812*L-0.0323*(L-U)-39.5) ≤ W + 0.377*(L-U) + 556 + Q)
    (h₈ : 0 ≤ Q) :
    D + 0.499*R ≤ Q := by
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

/-- A slow segment ending between two arrivals can be charged starting
at a date between `v-401` and `v`. The charge ends at `t-401`,
which makes the charges disjoint when these estimates are summed. -/
theorem Arm.marked (h : Arm Λ d w y z p q u g L a e) (hv : a+688 ≤ v)
    (he : t ≤ e) (hn : ¬bad d w L v) (ht : ¬bad d w L t)
    (hb : ∀ i, v < i → i < t → bad d w L i) (hi : v < i) (hi' : i ≤ t)
    (hs : s+494 ≤ i) (ha : a ≤ s ∨ i ≤ s+987)
    (hr : d s i ≤ 0.00812*((i:ℝ)-s)) :
    ∃ r, v-401 ≤ r ∧ r ≤ v ∧ r ≤ t-401 ∧
      excess d a t - excess d a v + pending d r v ≤ seg g v t + seg (cash u p) r (t-401) := by
  have hl := h.start
  have hu := spread h.path (ha.imp_left hl.trans) hi hn hr
  have h₀ : a ≤ s := by
    rcases ha with h|h
    · exact h
    have hh : (a:ℝ)+688 ≤ v := by exact_mod_cast hv
    have he : (i:ℝ) ≤ s+987 := by exact_mod_cast h
    exact_mod_cast (by linarith only [hh,he,hu] : (a:ℝ) ≤ s)
  obtain ⟨hj,hj'⟩ := post h.path hs (hl.trans h₀) hi.le hi' ht hr
  have hav := (le_add_of_nonneg_right (by decide : (0:ℤ) ≤ 688)).trans hv
  obtain ⟨hf,hg⟩ := h.segment hav (hi.trans_le hi') he ht hb
  have hv₀ := sub_le_self v (by decide : (0:ℤ) ≤ 401)
  have hvt := hi.le.trans hj
  rcases le_or_gt (s+1400) i with hh|hh
  · refine ⟨v,hv₀,le_rfl,hvt,?_⟩
    rw [pending,seg_empty]
    linarith only [hg,hj',show (s:ℝ)+1400 ≤ i by exact_mod_cast hh,
      seg_nn (cash_nn h.toRegular h.funds) v (t-401)]
  let r := max s (v-401)
  have hrs : s ≤ r := le_max_left ..
  have hri : r < i :=
    max_lt ((lt_add_of_pos_right _ (by decide : (0:ℤ) < 494)).trans_le hs) (hv₀.trans_lt hi)
  have hrj : i ≤ r+580000 :=
    hh.le.trans (add_le_add hrs (by decide : (1400:ℤ) ≤ 580000))
  have hpast : v-401 ≤ min r v := le_min (le_max_right ..) hv₀
  refine ⟨min r v,hpast,min_le_right ..,min_le_of_right_le hvt,?_⟩
  apply le_trans _ (add_le_add_right (seg_mono (cash_nn h.toRegular h.funds)
    (min_le_left r v) hj) (seg g v t))
  unfold cash
  rw [seg_add,seg_mul,pending]
  have hp := seg_nn h.ppos r i
  rcases le_or_gt 1 (seg p r i) with h₁|h₁
  · have hv' := h.path.unit.upper (min_le_right r v)
    have hh : (v:ℝ) ≤ ↑(min r v) + (401:ℝ) := by exact_mod_cast (sub_le_iff_le_add.mp hpast)
    linarith only [hf,hh,hv',h₁,seg_nn h.funds.nn r i]
  have hq := h.funds.cover hri hrj h₁
  have hw := h.rows.lower hri.le
  have hd : (s:ℝ)+494 ≤ i := by exact_mod_cast hs
  rcases le_or_gt v s with hs'|hs'
  · rw [show r = s from max_eq_left (hv₀.trans hs')] at hq hw hp ⊢
    rw [min_eq_right hs',seg_empty]
    linarith only [hf,hq,hw,hr,hd,hp]
  have hvd := floor_back h.path hs' (.inl (hl.trans h₀)) hn
  have ht₁ := h.path.tri s i v
  rw [h.path.symm i v] at ht₁
  have hmi : d s v ≤ seg (steps d) v i + 0.00812*((i:ℝ)-s) := by
    linarith only [ht₁,h.path.across hi.le,hr]
  have hrv : r ≤ v := max_le hs'.le hv₀
  rw [min_eq_left hrv]
  have hrw := h.rows.covers r i
  rw [← seg_join _ hrv hi.le] at hrw
  suffices excess d a t - excess d a v - seg g v t + 0.499*seg (steps d) r v ≤
      seg u r i by linarith only [this,hp]
  rcases le_total (v-401) s with h₁|h₁
  · rw [show r = s from max_eq_left h₁] at hq hw hrw ⊢
    refine close_cost (by linarith only [hd]) (by linarith only [hf]) ?_ hrw hw ?_
    · linarith only [hmi,strong h.path hs' (.inl (hl.trans h₀)) hn,(bill_bound h.rows hs'.le).1]
    linarith only [hq,hr]
  have hr' : r = v-401 := max_eq_right h₁
  have hpost := (post h.path hs (hl.trans h₀) (le_refl i) hi' ht hr).2
  rw [← seg_join (steps d) hi.le hi'] at hg
  have hrv' : r < v := by rw [hr']; exact sub_lt_self v (by decide)
  have hdr := drift h.path h.rows (hl.trans h₀) hrs hrv' hn
  have hr₁ := h.path.tri r s i
  rw [h.path.symm r s] at hr₁
  have hre : (r:ℝ) = v-401 := by rw [hr']; push_cast; rfl
  refine far_cost (M:=seg (steps d) v i) (W:=seg w r i)
    (L:=(i:ℝ)-s) (U:=(r:ℝ)-s) (T:=d s r)
    (by linarith only [hg,hpost]) (by linarith only [hvd,hmi,hre])
    (by linarith only [hdr,hmi]) (h.path.gap hrs)
    (by linarith only [h.path.unit.upper hi.le,hre])
    (by linarith only [hw]) (by linarith only [hr₁,hr,hq]) (seg_nn h.funds.nn r i)

theorem Arm.consecutive (h : Arm Λ d w y z p q u g L a e) (hv : a+688 ≤ v)
    (hvt : v < t) (he : t ≤ e) (hn : ¬bad d w L v) (ht : ¬bad d w L t)
    (hb : ∀ i, v < i → i < t → bad d w L i) :
    excess d a t - excess d a v ≤ seg (windowFee Λ d 494) v t ∨
    ∃ r, v-401 ≤ r ∧ r ≤ v ∧ r ≤ t-401 ∧
      excess d a t - excess d a v + pending d r v ≤ seg g v t + seg (cash u p) r (t-401) := by
  by_cases hc : ∀ i, v < i → i ≤ t → Clear d Λ i 494 (max (494+494-1) (i-a).toNat)
  · left
    rw [← h.path.increments (by omega : a ≤ t),← seg_join _ (by omega : a ≤ v) hvt.le,
      ← h.path.increments (by omega : a ≤ v),add_sub_cancel_left]
    refine seg_le fun i hi hi' => ?_
    simpa only [add_sub_cancel_right] using fee_at h.path (by decide : 0 < 494)
      (by omega : a+↑(494:ℕ) ≤ i+1) (hc (i+1) (by omega) (by omega))
  unfold Clear at hc
  push Not at hc
  obtain ⟨i,hi,hi',j,hj,hj',hj''⟩ := hc
  have hh : d (i-↑j) i ≤ 0.00812*((i:ℝ)-↑(i-(j:ℤ))) := by
    rw [Int.cast_sub,Int.cast_natCast,sub_sub_cancel]
    exact hj''.trans (small h.path.base hj)
  obtain ⟨r,hr,hr',hr'',he⟩ := h.marked hv he hn ht hb hi hi' (by omega) (by omega) hh
  exact .inr ⟨r,hr,hr',hr'',he⟩

end StandardMapModerateThreshold.Saddle

/-!
## The first arrival and the unmarked prefix of each arm
-/

namespace StandardMapModerateThreshold.Saddle

open Real MeasureTheory Set Filter Long Balance OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g u : ℤ → ℝ}
variable {i j : ℕ} {a t s r L : ℤ}

local notation "μ₀" => OAI.StandardMapEntropy.area
open scoped Classical

variable {v i e : ℤ} {D : ℝ}
open High (fee_nn windowFee last_before)

/-- The first unmarked segment is accounted for directly. Its charges
stop at the same cut at which the sliding windows can begin. -/
def Initial (p : ℤ → ℝ) (a c : ℤ) := a ≤ c ∧ c ≤ a+3200 ∧ seg p a c < 1

theorem initial_self (p : ℤ → ℝ) (a : ℤ) : Initial p a a :=
  ⟨le_rfl,by omega,by rw [seg_empty]; norm_num⟩

def part (Λ : ℝ) (d : ℤ → ℤ → ℝ) (a c t : ℤ) :=
  excess d a c + seg (windowFee Λ d 494) (max (a+986) c) t

theorem part_mono (hd : Path Λ d) (a c : ℤ) (ht : t ≤ e) :
    part Λ d a c t ≤ part Λ d a c e :=
  add_le_add le_rfl (seg_mono (fee_nn hd 494) le_rfl ht)

theorem part_self (hd : Path Λ d) (a t : ℤ) : 0 ≤ part Λ d a a t := by
  rw [part,excess_empty hd,zero_add]
  exact seg_nn (fee_nn hd 494) _ _

theorem Arm.first (h : Arm Λ d w y z p q u g L a e) (ht : a ≤ t) (he : t ≤ e)
    (hn : ¬bad d w L t) (hb : ∀ i, a+986 ≤ i → i < t → bad d w L i)
    (har : a ≤ r) (hrt : r ≤ t) :
    ∃ c, Initial p a c ∧ c ≤ r ∧
    excess d a t ≤ 38 + seg g (a+1) t + seg (cash u p) a r + pending d r t + part Λ d a c t := by
  have hp := h.path
  have hg := seg_nn h.nn (a+1) t
  have hu := seg_nn (cash_nn h.toRegular h.funds) a r
  have hu' := pending_nn hp r t
  have hx := part_self hp a t
  rcases ht.eq_or_lt with rfl|ht
  · refine ⟨a,initial_self ..,har,?_⟩
    rw [excess_empty hp]
    linarith only [hg,hu,hu',hx]
  have hc : seg (steps d) a t ≤ 1382 + seg g (a+1) t := by
    rcases le_or_gt (a+986) t with h₁|h₁
    · have hm := h.pay (by omega : a < a+986) h₁ he hb
      have hh := hp.unit.upper (by omega : a ≤ a+986)
      push_cast at hh
      rw [← seg_join _ (by omega : a ≤ a+986) h₁]
      linarith only [hm,hh,seg_mono h.nn (by omega : a+1 ≤ a+986) (le_refl t)]
    linarith only [hg,hp.unit.upper ht.le,show (t:ℝ) < a+986 by exact_mod_cast h₁]
  rcases le_or_gt 1 (seg p a r) with h₁|h₁
  · refine ⟨a,initial_self ..,har,?_⟩
    unfold cash excess
    rw [seg_add,seg_mul]
    linarith only [strong hp ht (.inl h.start) hn,(bill_bound h.rows ht.le).1,hg,hc,h₁,
      seg_nn h.funds.nn a r,hu',hx]
  rcases le_or_gt t (a+3200) with hv|hv
  · refine ⟨r,⟨har,hrt.trans hv,h₁⟩,le_rfl,?_⟩
    have hd : 0.501*seg (steps d) r t - 3 ≤ d a t - d a r := by
      rcases hrt.eq_or_lt with rfl|hr
      · rw [seg_empty]; linarith only
      exact drift hp h.rows h.start har hr hn
    unfold part excess pending
    linarith only [hd,hg,hu,seg_join (steps d) har hrt,
      seg_nn (fee_nn hp 494) (max (a+986) r) t]
  refine ⟨a,initial_self ..,har,?_⟩
  unfold excess
  linarith only [hc,hu,hu',hx,floor_back hp ht (Or.inl h.start) hn,
    show (a:ℝ)+3200 < t by exact_mod_cast hv]

theorem Arm.upto (h : Arm Λ d w y z p q u g L a e) (ht : a ≤ t) (he : t ≤ e)
    (hn : ¬bad d w L t ∨ t = a) (har : a ≤ r) (hr : t-401 ≤ r) (hrt : r ≤ t) :
    ∃ c, Initial p a c ∧ c ≤ r ∧
    excess d a t ≤ 38 + seg g (a+1) t + seg (cash u p) a r + pending d r t + part Λ d a c t := by
  have hm := cash_nn h.toRegular h.funds
  refine induct_down_to a
    (fun t => a ≤ t → t ≤ e → (¬bad d w L t ∨ t = a) →
      ∀ r, a ≤ r → t-401 ≤ r → r ≤ t →
      ∃ c, Initial p a c ∧ c ≤ r ∧ excess d a t ≤ 38 + seg g (a+1) t + seg (cash u p) a r + pending d r t
        + part Λ d a c t) ?_ ?_ ht he hn r har hr hrt
  · intro j hj hj' _ _ r _ _ _
    refine ⟨a,initial_self ..,by omega,?_⟩
    rw [hj.antisymm hj',excess_empty h.path]
    linarith only [seg_nn h.nn (a+1) a,seg_nn hm a r,pending_nn h.path r a,part_self h.path a a]
  intro j hj _ ih _ hje hn' r ha hr hj'
  have hv : ¬bad d w L j := hn'.resolve_right (by omega)
  by_cases hb : ∀ i, a+986 ≤ i → i < j → bad d w L i
  · exact h.first (by omega) hje hv hb ha hj'
  push Not at hb
  obtain ⟨v,hv₁,hvj,hv',hs⟩ := last_before hb
  rcases h.consecutive (by omega) hvj hje hv' hv
    (fun i hi hi' => not_not.mp (hs i hi hi')) with hc|⟨s,hs₀,hs₁,hs₂,hc⟩
  · let z := min v r
    obtain ⟨c,hc₀,hc₁,hu⟩ := ih v hvj (by omega) (hvj.le.trans hje) (.inl hv') z (by unfold z; omega)
      (by unfold z; omega) (by unfold z; omega)
    have hp : pending d z v ≤ pending d r j := by
      unfold pending z
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases le_total v r with hvz|hvz
      · rw [min_eq_left hvz,seg_empty]; exact seg_nn h.path.unit.floor _ _
      rw [min_eq_right hvz]; exact seg_mono h.path.unit.floor le_rfl hvj.le
    have hz : z ≤ v := min_le_left ..
    refine ⟨c,hc₀,hc₁.trans (min_le_right ..),?_⟩
    unfold part at hu ⊢
    rw [← seg_join _ (max_le hv₁ (hc₁.trans hz)) hvj.le]
    linarith only [hu,hc,hp,seg_mono hm (le_refl a) (show z ≤ r from min_le_right ..),
      seg_mono h.nn (le_refl (a+1)) hvj.le]
  obtain ⟨c,hc₀,hc₁,hu⟩ := ih v hvj (by omega) (hvj.le.trans hje) (.inl hv') s (by omega) hs₀ hs₁
  refine ⟨c,hc₀,by omega,?_⟩
  unfold part at hu ⊢
  rw [← seg_join g (by omega : a+1 ≤ v) hvj.le,
    ← seg_join _ (by omega : a ≤ s) (by omega : s ≤ r),
    ← seg_join _ (max_le hv₁ (hc₁.trans hs₁)) hvj.le]
  linarith only [hu,hc,seg_mono hm (le_refl s) hr,pending_nn h.path r j,seg_nn (fee_nn h.path 494) v j]

theorem Arm.last (h : Arm Λ d w y z p q u g L a e) :
    ∃ t, a ≤ t ∧ t ≤ e ∧ (¬bad d w L t ∨ t = a) ∧
      ∀ i, t < i → i ≤ e → bad d w L i := by
  have hx : ∃ i, a ≤ i ∧ i < e+1 ∧ (¬bad d w L i ∨ i = a) :=
    ⟨a,le_rfl,by have := h.stop; omega,Or.inr rfl⟩
  obtain ⟨t,ht,ht',hn,hb⟩ := last_before hx
  exact ⟨t,ht,by omega,hn,fun i hi hi' =>
    not_not.mp fun hn' => hb i hi (by omega) (Or.inl hn')⟩

def side (p u : ℤ → ℝ) (a e : ℤ) := seg (cash u p) a (e-1)

theorem Arm.terminal (h : Arm Λ d w y z p q u g L a e)
    (hm : ∀ t, a ≤ t → t ≤ e → d a t ≤ d a e + D) :
    ∃ c s, Initial p a c ∧ c ≤ e-1 ∧ a < s ∧ s ≤ e ∧ (∀ i, s ≤ i → i < e → bad d w L i) ∧
      excess d a e ≤ 39 + seg g (a+1) s + side p u a e + part Λ d a c e +
        seg (steps d) s e + D := by
  obtain ⟨t,ht,ht',hn,hb⟩ := h.last
  have ha := h.stop
  let s := min (t+1) e
  have hs : s ≤ t+1 := min_le_left _ _
  have hs' : s ≤ e := min_le_right _ _
  have hts : t ≤ s := by unfold s; omega
  let r := min t (e-1)
  obtain ⟨c,hc,hcr,hr⟩ := h.upto ht ht' hn (r:=r) (by unfold r; omega)
    (by unfold r; omega) (by unfold r; omega)
  refine ⟨c,s,hc,hcr.trans (min_le_right ..),by unfold s; omega,hs',?_,?_⟩
  · intro i hi hi'
    exact hb _ (by unfold s at hi; omega) hi'.le
  have hp : pending d r t + seg (steps d) t s ≤ 1 := by
    unfold pending r s
    rcases lt_or_eq_of_le ht' with hh|hh
    · rw [min_eq_left (by omega : t ≤ e-1),seg_empty]
      have hv := h.path.unit.upper (by omega : t ≤ min (t+1) e)
      linarith only [hv,show (↑(min (t+1) e):ℝ) ≤ t+1 by exact_mod_cast hs]
    rw [hh,min_eq_right (by omega : e ≤ e+1),min_eq_right (by omega : e-1 ≤ e),seg_empty]
    have hv := h.path.unit.upper (by omega : e-1 ≤ e)
    push_cast at hv
    linarith only [hv]
  have ht₁ : excess d a e - excess d a t ≤ seg (steps d) t s + seg (steps d) s e + D := by
    unfold excess
    rw [← seg_join _ ht ht',← seg_join _ hts hs']
    linarith only [hm t ht ht']
  unfold side
  linarith only [hr,hp,ht₁,seg_mono h.nn (le_refl (a+1)) hts,
    seg_mono (cash_nn h.toRegular h.funds) (le_refl a) (show r ≤ e-1 from min_le_right ..),part_mono h.path a c ht']

end StandardMapModerateThreshold.Saddle
