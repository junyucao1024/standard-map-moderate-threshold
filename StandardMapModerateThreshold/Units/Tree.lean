module

public import StandardMapModerateThreshold.Units.Rates

/-!
# A check of the time and phase estimates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b r B : ℝ}

open Beam Ripple Swing Vault
open Gauge (Fr unit unit_val)
open Traverse (Chunk Lead)
variable {p w H : ℝ}
variable {u v : Arm k B}
variable {A T L₀ H₀ : Fr}
variable {J Y₀ Y₁ : Fr}

def Pays (l h : Fr) :=
  ∀ ⦃k B : ℝ⦄ (u v : Arm k B), K k ≤ 10000 → u.ρ = 0.5 → v.ρ ∈ Icc 0.05 0.5 →
    v.ρ ∈ Icc l.val h.val → ∀ w x, Centered x → Gap u v w x

def total (h t c p f g : Fr) :=
  unit 650030 + unit 148220*(f+g) + fees h t c p

def audit (h t c p f g : Fr) := decide (total h t c p f g ≤ unit 148220*t)

theorem paid_of_total (hK : K k ≤ 10000) (hu : u.ρ = 0.5)
    (hv : v.ρ ∈ Icc 0.05 0.5) (hr : v.ρ ≤ H₀.val) (hc : 0 < A.val)
    (h : Chunk x a b) (ht : b-a=T.val)
    (ticket : Traverse.swing H₀.val (b-a) ≤ J.val ∨
      (Lead u v a b ∧ 1.063086*Traverse.count H₀.val (b-a) ≤ J.val))
    (hf : b-a-net u A.val a b ≤ Y₀.val) (hg : b-a-net v A.val a b ≤ Y₁.val)
    (ha : audit H₀ T A J Y₀ Y₁) (w : ℝ) : Gap u v w x := by
  have hi := Traverse.collect hK h hu hv hr hc ticket w
  have hd := Fr.le.mp (of_decide_eq_true ha)
  simp only [total,Fr.val_add,Fr.val_mul,fees_eq,
    show (unit 650030).val = 0.65003 by norm_num [unit_val],
    show (unit 148220).val = 0.14822 by norm_num [unit_val],← ht] at hd
  apply gap_of_len u v w x (Ioo_subset_Icc_self.trans h.part)
  linarith only [hd,hi,hf,hg]

structure Middle where
  time : ℕ
  clip : ℕ
  fast : Height
  slow : Height

namespace Middle

def check (p : Middle) (l h : Fr) : Bool :=
  let c := unit p.clip
  let t := unit p.time
  let r := radius t
  decide (0 < c) && decide (Fr.nat 9 ≤ t) && decide (t ≤ Fr.nat 18) &&
    leads h t && p.fast.valid half half r c && p.slow.valid l h r c &&
    audit h t c (lead h t) (p.fast.weight half half t r c) (p.slow.weight l h t r c)

theorem sound {p : Middle} (ha : p.check L₀ H₀) : Pays L₀ H₀ := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨hc,ht⟩,ht'⟩,hl⟩,hf⟩,hs⟩,ha⟩ := ha
  intro k B u v hK hu hv hr w x hx
  obtain ⟨a,b,h,he⟩ := chunk hx (t:=(unit p.time).val)
    (by simpa using Fr.le.mp ht) (by simpa using Fr.le.mp ht')
  have hh (z : ℝ) (hz : z ∈ Icc a b) : |z| ≤ (radius (unit p.time)).val := by
    rw [radius_eq,← he]; exact h.span z hz
  have hu' : u.ρ ∈ Icc half.val half.val := by rw [half_eq,hu]; exact left_mem_Icc.mpr le_rfl
  apply paid_of_total hK hu hv hr.2 (Fr.pos hc) h he _ (Height.weight_ok h.toSpan hf hu'
    (Fr.pos hc) he hh) (Height.weight_ok h.toSpan hs hr (Fr.pos hc) he hh) ha w
  exact Or.inr ⟨leads_ok h hu hr.2 he hl,by rw [lead_eq,he]⟩
end Middle

structure Upper where
  clip : ℕ
  fast : Split
  slow : Height

namespace Upper

def check (p : Upper) (l h : Fr) : Bool :=
  let c := unit p.clip
  let t := Fr.nat 18
  let r := unit 18020000
  decide (0 < c) && p.fast.check c && p.slow.valid l h r c &&
    audit h t c (swing h t) (p.fast.weight c) (p.slow.weight l h t r c)

theorem sound {p : Upper} (ha : p.check L₀ H₀) : Pays L₀ H₀ := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hc,hf⟩,hs⟩,ha⟩ := ha
  intro k B u v hK hu hv hr w x hx
  have H := Traverse.full hx
  have ht : x+9-(x-9) = (Fr.nat 18).val := by norm_num
  have hh := Height.weight_ok H.toSpan hs hr (Fr.pos hc) ht
    (fun z hz => (H.bound hz).trans (by norm_num [unit_val]))
  apply paid_of_total hK hu hv hr.2 (Fr.pos hc) H ht _ _ hh ha w
  · exact Or.inl (by rw [swing_eq,ht])
  rw [show x+9-(x-9) = 18 by ring]
  exact Split.total hx hu (Fr.pos hc) hf
end Upper

end StandardMapModerateThreshold.Units

/-!
## Four guards for the single-detector estimate
-/

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z a b r s C B : ℝ}

open Beam Ripple Swing Vault
open Oscillation (len)
open Gauge (Fr unit unit_val width width_ok bound_ok)

variable {q w : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {T U H₀ : Fr}
variable {J : Fr}
variable {S : Set ℝ}
open Gauge.Quads (start stop add_block)

structure Guard where
  radius : ℕ
  width : ℕ

namespace Guard

def amount (g : Guard) (T U : Fr) :=
  size half (low half half T) U (unit g.width)

def check (g : Guard) (T h : Fr) : Bool :=
  let r := unit g.radius
  decide (0 < low half half T) && decide (unit 125000 ≤ r) &&
    Gauge.width r (unit g.width) &&
    decide (unit 1001310*high h T ≤ unit 740000*((r-unit 1310)*low half half T))

theorem sound {g : Guard} (hg : g.check T H₀)
    (hu : u.ρ = 0.5) (hv : v.ρ ≤ H₀.val) (h : Swing.Span x a b)
    (hz : ∀ z ∈ Icc a b, |z| ≤ T.val) (hd : b-a=U.val) :
    ∃ r, 0.125 ≤ r ∧ Single.Steep u v r a b ∧
      len (Swing.edge u r) a b ≤ (g.amount T U).val := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hl,hr⟩,hw⟩,he⟩ := hg
  have hp := Fr.pos hl
  have hh (z : ℝ) (he : z ∈ Icc a b) : (low half half T).val ≤ u.rate z := by
    rw [low_eq hl,half_eq]
    exact (Traverse.band u (h.bound he) hu.le hu.ge (hz _ he)).1
  have hr' := (show 0.125 ≤ (unit 125000).val by norm_num [unit_val]).trans (Fr.le.mp hr)
  refine ⟨_,hr',?_,?_⟩
  · intro z ht hs
    have he' := Fr.le.mp he
    have hm : unit 1310 ≤ unit g.radius := Fr.le.mpr
      (le_trans (by norm_num [unit_val]) hr')
    simp only [Fr.val_mul,Fr.val_sub hm,show (unit 1001310).val = 1.00131 by norm_num [unit_val],
      show (unit 740000).val = 0.74 by norm_num [unit_val],
      show (unit 1310).val = 0.00131 by norm_num [unit_val],high_eq] at he'
    apply (flux_up (v:=v) (h.bound ht)).trans
    have hv' := (Traverse.band v (h.bound ht) hv le_rfl (hz _ ht)).2
    refine (mul_le_mul (by linarith only [show |v.wave z| ≤ 1 from abs_cos_le_one _] :
      |v.wave z|+0.00131 ≤ 1.00131) hv' (v.rate_pos (h.bound ht)).le (by norm_num)).trans
      (he'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact (mul_le_mul (sub_le_sub_right hs _) (hh _ ht) hp.le
      (by linarith only [hs,hr'])).trans (flux_lo (h.bound ht))
  have hi := edge_mass h hp hh (width_ok hw) (bound_ok _)
  apply hi.trans
  rw [hd]
  exact size_ok _ _ _ _ (hu.trans_le half_eq.ge)
end Guard

structure Edges where
  first : Guard
  second : Guard
  third : Guard
  fourth : Guard

namespace Edges

def check (g : Edges) (h : Fr) :=
  g.first.check (unit 9020000) h && g.second.check (unit 12020000) h &&
  g.third.check (unit 15020000) h && g.fourth.check (unit 18020000) h

def amount (g : Edges) :=
  g.first.amount (unit 9020000) (Fr.nat 9) + g.second.amount (unit 12020000) (Fr.nat 3) +
  g.third.amount (unit 15020000) (Fr.nat 3) + g.fourth.amount (unit 18020000) (Fr.nat 3)

theorem total {g : Edges} (hK : K k ≤ 10000) (hx : Centered x) (hr : v.ρ ≤ H₀.val)
    (hh₀ : Single.Rule u v x w S P) (hc : 0 < C) (hp : g.check H₀) :
    Single.owed u v C S P (x-9) (x+9) ≤ 0.16299*g.amount.val+12*(0.2445*(1/(K k*C))) := by
  let F := Single.owed u v C S P
  change F _ _ ≤ _
  have hF := Single.owed_tiles u v hc hh₀.meas P (x-9) (x+9)
  have step {s : ℝ} {T U : Fr} {q : Guard}
      (hv : q.check T H₀) (hs : 9 ≤ s) (hh : s ≤ 18)
      (hu : U.val ≤ s) (he : s+0.02 = T.val) :
      F (start x s) (stop x s) ≤ F (start x (s-U.val)) (stop x (s-U.val)) +
        (0.16299*(q.amount T U).val+3*(0.2445*(1/(K k*C)))) := add_block hx hF hs hh hu he.le (fun a b J hz hd => by
          obtain ⟨r,h₁,h₂,h₃⟩ := Guard.sound hv hh₀.first hr J hz hd
          exact Single.piece hK J hh₀ hc h₁ h₂ h₃)
  simp only [check,Bool.and_eq_true] at hp
  have h₁ := step (U:=Fr.nat 9) (s:=9) hp.1.1.1 le_rfl (by norm_num) (by norm_num) (by norm_num [unit_val])
  have h₂ := step (U:=Fr.nat 3) (s:=12) hp.1.1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [unit_val])
  have h₃ := step (U:=Fr.nat 3) (s:=15) hp.1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [unit_val])
  have h₄ := step (U:=Fr.nat 3) (s:=18) hp.2 (by norm_num) le_rfl (by norm_num) (by norm_num [unit_val])
  have hh : F (start x 0) (stop x 0) = 0 := by
    rw [show stop x 0 = start x 0 by unfold start stop; split <;> ring]
    have hu : x-9 ≤ start x 0 := by unfold start; split <;> linarith
    have hv : start x 0 ≤ x+9 := by unfold start; split <;> linarith
    linarith only [hF hu le_rfl le_rfl hv]
  have he : F (start x 18) (stop x 18) = F (x-9) (x+9) := by
    unfold start stop; split <;> congr 1 <;> ring
  norm_num only [Fr.val_nat,Nat.cast_ofNat,show (9:ℝ)-9=0 by norm_num,
    show (12:ℝ)-3=9 by norm_num,show (15:ℝ)-3=12 by norm_num,show (18:ℝ)-3=15 by norm_num] at h₁ h₂ h₃ h₄
  simp only [amount,Fr.val_add]
  linarith only [h₁,h₂,h₃,h₄,hh,he]

end Edges

end StandardMapModerateThreshold.Units

/-!
## Single-detector certificates for small second rates
-/

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t r B : ℝ}

open Beam Ripple Swing Vault
open Oscillation (len)
open Gauge (Fr unit unit_val sqr)

variable {p w H : ℝ}
variable {u v : Arm k B} {P : Polynomial ℝ}
variable {A L₀ H₀ : Fr}
variable {S : Set ℝ}

structure Direct where
  clip : ℕ
  guards : Edges
  slow : Height

namespace Direct

def charge (h : Fr) :=
  let t := Fr.nat 18
  unit 81500*price h + unit 244500*(Fr.nat 2*travel half t+Fr.nat 4*travel h t+Fr.nat 12)

def expenses (h c : Fr) :=
  charge h/(Fr.nat 1550*c) + unit 244500*(unit 47200*sqr h/(Fr.nat 1550*sqr c))*Fr.nat 18

def check (p : Direct) (l h : Fr) : Bool :=
  let c := unit p.clip
  let t := Fr.nat 18
  let r := unit 18020000
  decide (0 < c) && p.guards.check h && p.slow.valid l h r c &&
    decide (unit 650030 + unit 162990*(p.guards.amount+p.slow.weight l h t r c) +
      expenses h c ≤ unit 162990*t)

theorem charge_ok (h : Fr) : (charge h).val =
    0.0815*Traverse.price h.val +
    0.2445*(2*Traverse.travel 0.5 18+4*Traverse.travel h.val 18+12) := by
  norm_num [charge,price_eq,travel_eq,half_eq,unit_val]

theorem expenses_ok (h c : Fr) : (expenses h c).val =
    (charge h).val/(1550*c.val) + 0.2445*(0.0472*h.val^2/(1550*c.val^2))*18 := by
  norm_num [expenses,unit_val]

theorem owed_le (hK : K k ≤ 10000) (hx : Centered x) (hr : v.ρ ≤ H₀.val)
    (h : Single.Rule u v x w S P) (hp : (P.natDegree:ℝ) ≤ quoted u v)
    (hc : 0 < A.val) {g : Edges} (hg : g.check H₀) :
    0.16299*net v A.val (x-9) (x+9) - len S (x-9) (x+9) ≤
      0.16299*g.amount.val + (expenses H₀ A).val := by
  have H := Traverse.full hx
  have ht : x+9-(x-9) = 18 := by ring
  have hf := Traverse.phase H.toSpan h.first.le H.average
  have hs := Traverse.phase H.toSpan hr H.average
  rw [ht] at hf hs
  have hh := (Scorecard.rank_cap P (x-9) (x+9)).trans (hp.trans (Traverse.price_bound h.first.le hr))
  have hi : Single.cost P (x+9)-Single.cost P (x-9) +
      0.2445*(2*(u.phase (x+9)-u.phase (x-9))+4*(v.phase (x+9)-v.phase (x-9))+12) ≤
      (charge H₀).val := by
    rw [charge_ok]
    unfold Single.cost
    linarith only [hh,hf,hs]
  have := u.kp
  have hm := (mul_le_mul_of_nonneg_left hi (show 0 ≤ 1/(K k*A.val) by positivity)).trans
    (show 1/(K k*A.val)*(charge H₀).val ≤ (charge H₀).val/(1550*A.val) from by
      rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (Fr.nn _) (by positivity) (mul_le_mul_of_nonneg_right u.hi hc.le))
  have he := Edges.total hK hx hr h hc hg
  unfold Single.owed Single.debt at he
  rw [ht] at he
  rw [expenses_ok]
  linarith only [he,hm,Traverse.fee_le v hr hc]

theorem sound {p : Direct} (ha : p.check L₀ H₀) : Pays L₀ H₀ := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hc,hg⟩,hs⟩,ha⟩ := ha
  intro k B u v hK hu hv hr w x hx
  have H := Traverse.full hx
  have ht : x+9-(x-9) = (Fr.nat 18).val := by norm_num
  have hh := Height.weight_ok H.toSpan hs hr (Fr.pos hc) ht
    (fun z hz => (H.bound hz).trans (by norm_num [unit_val]))
  obtain ⟨S,P,h,hp,hv'⟩ := Single.detector u v hK hx hu hv w
  have hi := owed_le hK hx hr.2 h hp (Fr.pos hc) hg
  have hd := Fr.le.mp ha
  simp only [Fr.val_add,Fr.val_mul,
    show (unit 650030).val = 0.65003 by norm_num [unit_val],
    show (unit 162990).val = 0.16299 by norm_num [unit_val],← ht] at hd
  apply gap_of_len u v w x (Ioo_subset_Icc_self.trans H.part)
  linarith only [hi,hh,hd,hv' (x-9) (x+9)]

end Direct

end StandardMapModerateThreshold.Units

/-!
## Checking the interval cover by splitting and guarded leaves
-/

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k t a b B : ℝ} {n : ℕ}

open Beam Ripple Swing Vault
open Gauge (Fr unit)

variable {p : ℝ}
variable {u v : Arm k B}

inductive Tree where
  | direct (p : Direct)
  | middle (p : Middle)
  | upper (p : Upper)
  | split (cut : ℕ) (left right : Tree)

namespace Tree

def valid : Tree → Fr → Fr → Bool
  | .direct p, l, h => p.check l h
  | .middle p, l, h => p.check l h
  | .upper p, l, h => p.check l h
  | .split n a b, l, h => a.valid l (unit n) && b.valid (unit n) h

theorem sound (t : Tree) (l h : Fr) (hc : t.valid l h) : Pays l h := by
  induction t generalizing l h with
  | direct p => exact Direct.sound (p:=p) hc
  | middle p => exact Middle.sound (p:=p) hc
  | upper p => exact Upper.sound (p:=p) hc
  | split n a b ha hb =>
    rw [valid,Bool.and_eq_true] at hc
    intro k B u v hK hu hv hr
    rcases le_total v.ρ (unit n).val with h₁|h₂
    · exact ha _ _ hc.1 u v hK hu hv ⟨hr.1,h₁⟩
    exact hb _ _ hc.2 u v hK hu hv ⟨h₂,hr.2⟩

end Tree

end StandardMapModerateThreshold.Units
