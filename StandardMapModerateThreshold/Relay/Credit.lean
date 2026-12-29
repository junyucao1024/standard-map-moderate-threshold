module

public import StandardMapModerateThreshold.Relay.Units

/-!
# A common majorant for the two continuations
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x u a b r s C D B J : ℝ} {hk : 1550 ≤ K k}
variable {S : Set ℝ}
variable {G₀ : ℝ → ℝ} {δ : ℝ}

theorem price_main (h : Ticket (Ioi a) a B G₀) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {p : ℝ} (hsa : s < a) (hl : 300-s ≤ exp p*(a-s)) (ha' : a ≤ 300)
    (hd : Density k r 0.000422 300) (hk : 1550 ≤ K k)
    (hw : Window S) (hc : Cost k S δ) (hδ : 0 ≤ δ) :
    (∫ x in S, toll k r (Ioi a) G₀ s x) ≤
      (∫ x in S, baseCost k r (Ioi a) G₀ x) + B*(2*s)*(0.00335+0.000422*p) * Flow.span S δ := by
  let d := B*(2*s)
  have hp : 0 ≤ d := mul_nonneg h.cap (by positivity)
  have hi := (h.fee hs hsa k r).int_on hw.vol
  have hj := (h.base_pay k r).int_on hw.vol
  have hf : IntegrableOn (fun x => toll k r (Ioi a) G₀ s x - baseCost k r (Ioi a) G₀ x -
      d*0.00335) S := Integrable.sub (Integrable.sub hi hj) (integrableOn_const hw.vol)
  have hg : IntegrableOn (fun u => d*recip s u) (Ioc a 300) :=
    Integrable.const_mul (recip_int hsa _) d
  have hp' : 0 ≤ d*0.00335 := by positivity
  have he := hd.on_range hk hw hc (hs.trans hsa.le) le_rfl hf hg
    (fun u hu => mul_nonneg hp (one_div_nonneg.mpr (sub_nonneg.mpr (hsa.trans hu.1).le))) (by
      intro x _ hx
      exact (sub_le_self _ hp').trans (h.toll_difference hs hsa x hx.1)) (by
      intro x _ _ hx
      apply sub_nonpos.mpr
      by_cases ht : a < rad k r x
      · have hl : 300 < rad k r x := lt_of_not_ge fun hl => hx ⟨ht,hl⟩
        apply (h.toll_difference hs hsa x ht).trans
        apply mul_le_mul_of_nonneg_left _ hp
        unfold recip
        rw [div_le_iff₀ (by linarith only [hs',hl] : 0 < rad k r x - s)]
        linarith only [hs',hl]
      simpa [toll,baseCost,ht] using hp')
  have hi' : IntegrableOn (fun x => toll k r (Ioi a) G₀ s x - baseCost k r (Ioi a) G₀ x) S :=
    Integrable.sub hi hj
  rw [integral_sub hi' (integrableOn_const hw.vol),integral_sub hi hj,
    setIntegral_const,smul_eq_mul,integral_const_mul] at he
  have hl' := recip_price hsa ha' hl
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl' hp) (span_nn S hδ)
  change _ ≤ _ + d*(0.00335+0.000422*p) * Flow.span S δ
  have ht : volume.real S ≤ Flow.span S δ := le_add_of_nonneg_right hδ
  linarith only [he,hr,mul_le_mul_of_nonneg_left ht hp]

def fee (k : ℝ) (U : Set ℝ) := toll k (unit k) U (fun _ => 1) 0.2

theorem fee_pay {U : Set ℝ} (h : Ticket U a 1 (fun _ => 1)) (ha : 0.2 < a) (k : ℝ) :
    Pay (fee k U) := h.fee (by norm_num) ha k _

theorem total (hk : 1550 ≤ K k) (hw : Window S) (ho : Cost k S δ) (hδ : 0 ≤ δ) :
    (∫ x in S, fee k (Ioi 5.79) x) ≤ volume.real S + 0.0022 * Flow.span S δ := by
  have he : 300 - 0.2 ≤ exp 4*(5.79-0.2) := by linarith only [exp_four]
  have ht := price_main (Zoom.ticket_one 5.79) (by norm_num : (0:ℝ) ≤ 0.2)
    (by norm_num) (by norm_num) he (by norm_num) (wide_density hk) hk hw ho hδ
  have hb : (∫ x in S, baseCost k (unit k) (Ioi 5.79) (fun _ => 1) x) ≤ volume.real S := by
    have hh := setIntegral_mono_on (((Zoom.ticket_one 5.79).base_pay k (unit k)).int_on hw.vol)
      (integrableOn_const (C := (1:ℝ)) hw.vol) hw.op.measurableSet fun x _ =>
        show baseCost k (unit k) (Ioi 5.79) (fun _ => 1) x ≤ 1 by
          simp only [baseCost,indicator]; split <;> norm_num
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hh
  unfold fee
  linarith only [ht,hb,span_nn S hδ]

theorem short (hk : 1550 ≤ K k) (hw : Window S) (ho : Cost k S δ) (hδ : 0 ≤ δ) :
    (∫ x in S, fee k (Ioc 5.79 200) x) ≤ 0.083 * Flow.span S δ := by
  let J := Ioc (5.79:ℝ) 200
  have hi := ((ticket 5.79 200).fee (by norm_num : (0:ℝ) ≤ 0.2) (by norm_num)
    k (unit k)).int_on hw.vol
  have hg : IntegrableOn (fun u => 1 + 0.4*recip 0.2 u) J :=
    Integrable.add (integrableOn_const measure_Ioc_lt_top.ne)
      (Integrable.const_mul (recip_int (by norm_num : (0.2:ℝ)<5.79) 200) _)
  have ht := (fine_density hk).on_range hk hw ho
    (by norm_num : (0:ℝ) ≤ 5.79) (by norm_num : (200:ℝ) ≤ 210) hi hg
    (by intro u hu; have ht : 0 < u-0.2 := by linarith only [show 5.79 < u from hu.1]
        unfold recip; positivity)
    (by intro x _ hu; rw [toll,indicator_of_mem hu,Flow.rate,one_mul,Flow.extra,recip]
        apply le_of_eq; ring)
    (by intro x _ _ hu; rw [toll,indicator_of_notMem hu])
  have he := recip_price (by norm_num : (0.2:ℝ)<5.79) (by norm_num : (5.79:ℝ) ≤ 200)
    (by linarith only [exp_four] : 200-0.2 ≤ exp 4*(5.79-0.2))
  rw [integral_add (integrableOn_const measure_Ioc_lt_top.ne)
    (Integrable.const_mul (recip_int (by norm_num : (0.2:ℝ)<5.79) 200) _),
    integral_const_mul,setIntegral_const,volume_real_Ioc,max_eq_left (by norm_num),smul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [he])
    (span_nn _ hδ))

theorem split_fee (k x : ℝ) :
    fee k (Ioc 5.79 200) x + fee k (Ioi 200) x = fee k (Ioi 5.79) x := by
  unfold fee toll
  generalize rad k (unit k) x = u
  simp only [indicator,mem_Ioi,mem_Ioc]
  by_cases a : 5.79 < u
  · rcases le_or_gt u 200 with h|h
    · simp [a,h,h.not_gt]
    simp [a,h,h.not_ge]
  have b : ¬200 < u := by linarith only [a]
  simp [a,b]

theorem split_bill (hk : 1550 ≤ K k) (hw : Window S) (ho : Cost k S δ) (hδ : 0 ≤ δ) (hd : 0 ≤ D) (hc : D ≤ C) :
    C*(∫ x in S, fee k (Ioc 5.79 200) x) + D*(∫ x in S, fee k (Ioi 200) x) ≤
      D*volume.real S + (0.0022*C + 0.083*(C-D))*Flow.span S δ := by
  have hs := total hk hw ho hδ
  simp_rw [← split_fee] at hs
  rw [integral_add ((fee_pay (ticket 5.79 200) (by norm_num) k).int_on hw.vol)
    ((fee_pay (Zoom.ticket_one 200) (by norm_num) k).int_on hw.vol)] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hd,
    mul_le_mul_of_nonneg_left (short hk hw ho hδ) (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hc) (span_nn S hδ)]

end StandardMapModerateThreshold.Relay

/-!
## Two ways of advancing the test, with a guard interval for each cutoff
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x a b C R D : ℝ} {hk : 1550 ≤ K k}
variable {S P : Set ℝ} {g : ℝ → ℝ} {F G : Point → ℝ}

open Zoom (Trace ticket_one)
def cheap := Iic (5.802:ℝ)
def guardBand := Ioc (199.988:ℝ) 200.012
def shortBand := Ioc (5.79:ℝ) 200
def fastBand := Ioi (200:ℝ)

def applyGate (k : ℝ) (P : Set ℝ) (F : Point → ℝ) :=
  send k (unit k) P (fun _ => 1) F

def test (k : ℝ) (F G : Point → ℝ) (p : Point) :=
  (gate k (unit k) cheap p.1 + gate k (unit k) guardBand p.1) +
    (applyGate k shortBand F p + applyGate k fastBand G p)

theorem test_pay (k : ℝ) (hf : Pay F) (hg : Pay G) : Pay (test k F G) :=
  (((gate_pay k (unit k) measurableSet_Iic).add
    (gate_pay k (unit k) measurableSet_Ioc)).comp measurable_fst).add
      (((ticket 5.79 200).pay hf k _).add ((ticket_one 200).pay hg k _))

variable {δ : ℝ}

theorem cuts (hk : 1550 ≤ K k) (hw : Window S) (ho : Cost k S δ) (hδ : 0 ≤ δ) :
    (∫ x in S, gate k (unit k) cheap x + gate k (unit k) guardBand x) ≤
      0.00242*Flow.span S δ := by
  unfold cheap guardBand
  rw [integral_add ((gate_pay _ _ measurableSet_Iic).int_on hw.vol)
    ((gate_pay _ _ measurableSet_Ioc).int_on hw.vol)]
  have hh := gate_range hk (by norm_num : (0:ℝ) ≤ 5.802) (by norm_num) hw ho
  have ht := segment hk (by norm_num : (0:ℝ) ≤ 199.988)
    (by norm_num : (199.988:ℝ) ≤ 200.012) (by norm_num) hw ho
  linarith only [hh,ht,span_nn S hδ]

theorem goods (hk : 1550 ≤ K k) (hw : Window S) (ho : Cost k S δ) (hg : Graph 0.2 S g)
    (ha : 5.79 ≤ a) (ht : Ticket P a 1 (fun _ => 1)) (hf : Trace 0.2 F C R) :
    (∫ x in S, applyGate k P F (x,g x)) ≤
      C*(∫ x in S, fee k P x) + 4*(1/(a-0.2)*R)*Flow.span S δ := by
  have hp : 0 < a-0.2 := by linarith only [ha]
  exact send_le ht (by norm_num) (by linarith only [ha]) (unit_one hk) hw hg
    ho ((div_le_iff₀ hp).mpr (by linarith only [ha])) hf.pay
    hf.bound hf.mass hf.rest

variable {R' : ℝ}

def debit (C R D R' : ℝ) :=
  0.00242 + 0.0022*C + 0.083*(C-D) + 0.716*R + 0.0201*R'

theorem localized (hk : 1550 ≤ K k) (hf : Trace 0.2 F C R) (hg : Trace 0.2 G D R')
    (hc : D ≤ C)
    (hw : Window S) (ho : Cost k S δ) (hδ : 0 ≤ δ) (h : Graph 0.2 S g) :
    (∫ x in S, test k F G (x,g x)) ≤ D*volume.real S+debit C R D R' * Flow.span S δ := by
  have hn := hg.mass
  have hi := ((gate_pay k (unit k) (measurableSet_Iic (a := 5.802))).add
    (gate_pay k (unit k) (measurableSet_Ioc (a := 199.988) (b := 200.012)))).int_on hw.vol
  have hu : IntegrableOn (fun x => applyGate k shortBand F (x,g x)) S :=
    graph_int hw h ((ticket 5.79 200).pay hf.pay k _)
  have hv : IntegrableOn (fun x => applyGate k fastBand G (x,g x)) S :=
    graph_int hw h ((ticket_one 200).pay hg.pay k _)
  have h₁ := goods hk hw ho h (le_refl 5.79) (ticket 5.79 200) hf
  have h₂ := goods hk hw ho h (by norm_num) (ticket_one 200) hg
  have h₃ := split_bill hk hw ho hδ hn hc
  have h₄ := cuts hk hw ho hδ
  have h₅ := mul_nonneg hf.rest (span_nn S hδ)
  have h₆ := mul_nonneg hg.rest (span_nn S hδ)
  dsimp only [test,cheap,guardBand]
  unfold cheap guardBand at h₄
  rw [integral_add (g := fun x => applyGate k shortBand F (x,g x) + applyGate k fastBand G (x,g x)) hi (hu.add hv),integral_add hu hv]
  unfold Flow.span at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  unfold debit
  unfold shortBand fastBand
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem scan (hk : 1550 ≤ K k) (hf : Trace 0.2 F C R) (hg : Trace 0.2 G D R')
    (hc : D ≤ C) :
    Trace 0.2 (test k F G) (D+debit C R D R') (0.502*debit C R D R') := by
  have hn := hg.mass
  have hd : 0 ≤ debit C R D R' := by
    unfold debit
    linarith only [hc,hn,hf.rest,hg.rest]
  refine ⟨test_pay _ hf.pay hg.pay,?_,add_nonneg hn hd,by positivity⟩
  intro S hw g h
  exact (localized hk hf hg hc hw (cost hk hw le_rfl) (by norm_num) h).trans_eq
    (by unfold Flow.span; ring)

end StandardMapModerateThreshold.Relay

/-!
## A small integer certificate for the twenty remaining budgets
-/

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x J : ℝ} {i n : ℕ} {hk : 1550 ≤ K k}
variable {S : Set ℝ} {g : ℝ → ℝ}

open Zoom (Trace)

/-- A fast row skips up to four more checks. The modulo selects
the next block of five positions in both initial recursions. -/
def skip (n : ℕ) := max 1 (n % 5)

theorem skip_min (n : ℕ) : 1 ≤ skip n := le_max_left _ _
theorem skip_max (n : ℕ) : skip n ≤ 4 := by unfold skip; omega

def audit (k : ℝ) : ℕ → Point → ℝ
  | 0 => fun _ => 0
  | n+1 => test k (audit k n) (audit k (n-Relay.skip n))

def readings : List (ℕ × ℕ) := [
  (0,0),
  (242000,121484),
  (349601,175500),
  (397445,199517),
  (418717,210196),
  (428176,214944),
  (820569,201730),
  (853309,213417),
  (864467,219018),
  (869428,221509),
  (871634,222616),
  (1277375,204789),
  (1301225,215655),
  (1311037,220580),
  (1315399,222770),
  (1317339,223744),
  (1725137,205689),
  (1748753,216570),
  (1758555,221491),
  (1762914,223679),
  (1764852,224652)]

def cell (n : ℕ) := readings[n]?.getD (0,0)

def valid (U V W : ℕ × ℕ) :=
  let J := 2420000000 + 852*U.1 + 7160*U.2 + 201*V.2
  V.1 ≤ U.1 ∧ J + 9170*V.1 ≤ 10000*W.1 ∧ 502*J ≤ 10000000*W.2 + 502*830*V.1

instance (U V W : ℕ × ℕ) : Decidable (valid U V W) := by unfold valid; dsimp; infer_instance

theorem verified : ∀ i : Fin 20, valid (cell i) (cell (i-Relay.skip i)) (cell (i+1)) := by
  decide +kernel

def mass (U : ℕ × ℕ) := (U.1:ℝ)/100000000
def height (U : ℕ × ℕ) := (U.2:ℝ)/100000000

theorem sound {U V W : ℕ × ℕ} (h : valid U V W) :
    mass V ≤ mass U ∧
      mass V + debit (mass U) (height U) (mass V) (height V) ≤ mass W ∧
      0.502*debit (mass U) (height U) (mass V) (height V) ≤ height W := by
  obtain ⟨hl,hm,hr⟩ := h
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hm' := Nat.cast_le (α := ℝ) |>.mpr hm
  have hr' := Nat.cast_le (α := ℝ) |>.mpr hr
  push_cast at hm' hr'
  unfold debit mass height
  constructor
  · gcongr
  constructor <;> linarith only [hm',hr']

theorem priced (hk : 1550 ≤ K k) (hn : n ≤ 20) :
    Trace 0.2 (audit k n) (mass (cell n)) (height (cell n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [audit,show mass (cell 0) = 0 by norm_num [mass,cell,readings],
        show height (cell 0) = 0 by norm_num [height,cell,readings]]
      exact Zoom.trace_zero _
    | succ n =>
      have ht := verified ⟨n,hn⟩
      dsimp only at ht
      obtain ⟨hc,hm,hr⟩ := sound ht
      rw [audit]
      exact (scan hk (ih n (by omega) (by omega)) (ih (n-Relay.skip n) (by omega) (by omega)) hc).mono
        le_rfl hm hr

def fraction (p : ℝ) : ℝ := if p ≤ 0.85 then 0.5 else 0.75

theorem local_cost (hk : 1550 ≤ K k) (p : ℝ) {S : Set ℝ}
    (hw : Window S) (hv : volume.real S ≤ Lens.reach p) :
    Cost k S (fraction p-volume.real S) ∧ volume.real S ≤ fraction p := by
  rw [fraction]
  split
  next h =>
    have he : volume.real S ≤ 0.247 := hv.trans (by rw [Lens.reach]; split_ifs <;> norm_num)
    exact ⟨short_cost hk hw he,he.trans (by norm_num)⟩
  exact ⟨wide_cost hk hw (hv.trans (Lens.reach_le _)),hv.trans ((Lens.reach_le _).trans (by norm_num))⟩

theorem initial_price (hk : 1550 ≤ K k) (p : ℝ) :
    Pay (audit k 20) ∧ Lens.ShortBound 0.17 (audit k 20) 0.01317339 (0.00447513*fraction p) (Lens.reach p) := by
  refine ⟨(priced hk le_rfl).pay,?_⟩
  intro S hw hv g hg
  have he := localized hk (priced hk (by decide : 19 ≤ 20)) (priced hk (by decide : 15 ≤ 20))
    (by norm_num [mass,cell,readings]) hw (local_cost hk p hw hv).1
    (sub_nonneg.mpr (local_cost hk p hw hv).2) (hg.mono (by norm_num))
  rw [show cell 15 = (1317339,223744) by decide +kernel,
      show cell 19 = (1762914,223679) by decide +kernel] at he
  rw [show 20 = (19:ℕ)+1 from rfl,audit]
  change (∫ x in S, test k (audit k 19) (audit k 15) (x,g x)) ≤ _
  apply he.trans
  unfold debit mass height Flow.span
  dsimp only
  have hm : 0 ≤ fraction p := by rw [fraction]; split <;> norm_num
  linarith only [hm]

end StandardMapModerateThreshold.Relay
