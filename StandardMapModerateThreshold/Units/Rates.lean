module

public import StandardMapModerateThreshold.Single.Piece
public import StandardMapModerateThreshold.Gauge.Partition

/-!
# Rational bounds for the angular averages
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x y z t a b B : ℝ}

open Beam Ripple Swing Vault
open Gauge (Fr unit unit_val sqr width width_ok bound_ok)

variable {p q m w : ℝ}
variable {u : Arm k B}
variable {A D₀ T L₀ H₀ Y : Fr}
def half := unit 500000

def low (l h t : Fr) := l-unit 47000*sqr h*t
def high (h t : Fr) := h+unit 47000*sqr h*t

def drift (h m t : Fr) := 1 / m + (unit 47000 * sqr h / sqr m) * t / Fr.nat 2

theorem half_eq : half.val = 0.5 := by norm_num [half,unit_val]

theorem low_eq (hp : 0 < low L₀ H₀ T) :
    (low L₀ H₀ T).val = L₀.val-0.047*H₀.val^2*T.val := by
  have he : unit 47000*sqr H₀*T ≤ L₀ := by
    let Y := unit 47000*sqr H₀*T
    change 0*(L₀.den*Y.den) < (L₀.num*Y.den-L₀.den*Y.num)*1 at hp
    rw [zero_mul,mul_one] at hp
    exact (Nat.mul_comm ..).trans_le (show L₀.den*Y.num ≤ L₀.num*Y.den by omega)
  norm_num [low,Fr.val_sub he,unit_val]

theorem high_eq (h t : Fr) : (high h t).val = h.val+0.047*h.val^2*t.val := by
  norm_num [high,unit_val]

theorem drift_eq (h m t : Fr) :
    (drift h m t).val = 1/m.val+0.047*h.val^2/m.val^2*t.val/2 := by
  norm_num [drift,unit_val]

def size (h m t p : Fr) := p*t+Gauge.bound p*drift h m t

theorem size_ok (h m t p : Fr) (hu : u.ρ ≤ h.val) :
    p.val*t.val+(Gauge.bound p).val*(1/m.val+0.047*u.ρ^2/m.val^2*t.val/2) ≤
      (size h m t p).val := by
  rw [size,Fr.val_add,Fr.val_mul,Fr.val_mul,drift_eq]
  have hm := m.nn
  have ht := t.nn
  have hd := (Gauge.bound p).nn
  have := u.posρ
  gcongr

structure Height where
  mid : ℕ
  top : ℕ

namespace Height

def ratio (y : Fr) := unit 123690/y
def mean (h : Height) (y : Fr) :=
  ratio y*unit 80000 + (1-ratio y) * ((unit 80000+Fr.nat 2*unit h.mid+unit h.top)/Fr.nat 4)

def check (h : Height) (y : Fr) : Bool :=
  decide (unit 123690 < y) &&
  width ((unit 125000+y+unit 1310)/Fr.nat 2) (unit h.mid) &&
  width (unit 1310+y) (unit h.top)

def weight (h : Height) (l u t T c : Fr) :=
  size u (low l u T) t (h.mean (c / low l u T))

def valid (h : Height) (l u T c : Fr) : Bool := decide (0 < low l u T) && h.check (c / low l u T)

variable {h : Height}

theorem lower (hv : h.check Y) : 0.12369 < Y.val := by
  have hh := Fr.lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hv).1).1)
  norm_num [unit_val] at hh ⊢
  exact hh

theorem mean_eq (hv : h.check Y) : (h.mean Y).val =
    (0.125-0.00131)/Y.val*0.08+(1-(0.125-0.00131)/Y.val)*
      ((0.08+2*(unit h.mid).val+(unit h.top).val)/4) := by
  have hp := lower hv
  have hh : ratio Y ≤ 1 := by
    apply Fr.le.mpr
    rw [ratio,Fr.val_div,Fr.val_one,div_le_iff₀ (by linarith only [hp] : 0 < Y.val),one_mul]
    exact (by norm_num [unit_val] : (unit 123690).val ≤ 0.12369).trans hp.le
  simp only [mean,Fr.val_add,Fr.val_mul,Fr.val_div,Fr.val_sub hh,Fr.val_one]
  norm_num [ratio,unit_val]

theorem mass (hv : h.check Y) :
    Mass (veil 0.125 Y.val) (h.mean Y).val (Gauge.bound (h.mean Y)).val := by
  refine veil_mass (w:=0.08) (p:=(unit h.mid).val) (q:=(unit h.top).val)
    (by norm_num) (by linarith only [lower hv]) (Width.cube (by norm_num)
      (by norm_num) (by norm_num)) ?_ ?_ (mean_eq hv).ge (bound_ok _)
  · have hh := width_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2
    norm_num [unit_val] at hh ⊢
    exact hh
  have hh := width_ok (Bool.and_eq_true_iff.mp hv).2
  norm_num [unit_val] at hh ⊢
  exact hh

theorem weight_ok (J : Swing.Span x a b) (hv : h.valid L₀ H₀ T A)
    (hr : u.ρ ∈ Icc L₀.val H₀.val) (hc : 0 < A.val)
    (ht : b-a = D₀.val) (hz : ∀ z ∈ Icc a b, |z| ≤ T.val) :
    b-a-net u A.val a b ≤ (h.weight L₀ H₀ D₀ T A).val := by
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  have hh := (Bool.and_eq_true_iff.mp hv).2
  have hm := Fr.pos hp
  have hl (z : ℝ) (he : z ∈ Icc a b) : (low L₀ H₀ T).val ≤ u.rate z := by
    rw [low_eq hp]
    exact (Traverse.band u (J.bound he) hr.2 hr.1 (hz _ he)).1
  have hs := veil_estimate J hc hm hl (y:=(A/low L₀ H₀ T).val)
    (by rw [Fr.val_div,mul_div_cancel₀ _ hm.ne']) le_rfl
    (by linarith only [lower hh]) (mass hh)
  apply hs.trans
  rw [ht]
  exact size_ok _ _ _ _ hr.2

end Height
end StandardMapModerateThreshold.Units

/-!
## Two quarter-turn estimates for the faster wave
-/

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b B : ℝ}

open Beam Ripple Swing Vault
open Gauge (Fr unit unit_val)
open Traverse (Chunk)

variable {u : Arm k B}
variable {A D₀ : Fr}

def radius (t : Fr) := t + unit 20000

theorem radius_eq (t : Fr) : (radius t).val = t.val+0.02 := by norm_num [radius,unit_val]

theorem chunk (hx : Centered x) (ht : 9 ≤ t) (hu : t ≤ 18) :
    ∃ a b, Chunk x a b ∧ b-a=t := by
  obtain ⟨hl,hr⟩ := abs_le.mp (show |x| ≤ 9.02 from hx)
  have J := Traverse.full hx
  rcases le_total 0 x with hh|hh
  · have ha : x-9 ≤ x-9+t := by linarith only [ht]
    have hb : x-9+t ≤ x+9 := by linarith only [hu]
    refine ⟨_,_,⟨J.toSpan.sub le_rfl ha hb,?_,?_⟩,by ring⟩
    · rw [abs_of_nonneg (by linarith only [ht,hh] : 0 ≤ x-9+t)]
      linarith only [show |x-9| ≤ 9.04-x by rw [abs_le]; constructor <;> linarith only [hr]]
    intro z hz
    rw [abs_le]; constructor <;> linarith only [hz.1,hz.2,hr,hh,ht]
  have ha : x-9 ≤ x+9-t := by linarith only [hu]
  have hb : x+9-t ≤ x+9 := by linarith only [ht]
  refine ⟨_,_,⟨J.toSpan.sub ha hb le_rfl,?_,?_⟩,by ring⟩
  · rw [abs_of_nonpos (by linarith only [ht,hh] : x+9-t ≤ 0)]
    linarith only [show |x+9| ≤ 9.04+x by rw [abs_le]; constructor <;> linarith only [hl]]
  intro z hz
  rw [abs_le]; constructor <;> linarith only [hz.1,hz.2,hl,hh,ht]

structure Split where
  near : Height
  far : Height

namespace Split

def check (g : Split) (c : Fr) : Bool :=
  g.near.valid half half (unit 9020000) c && g.far.valid half half (unit 18020000) c

def weight (g : Split) (c : Fr) :=
  g.near.weight half half (Fr.nat 9) (unit 9020000) c+
  g.far.weight half half (Fr.nat 9) (unit 18020000) c

theorem total {g : Split} (hx : Centered x) (hu : u.ρ = 0.5)
    (hc : 0 < A.val) (hg : g.check A) :
    18-net u A.val (x-9) (x+9) ≤ (g.weight A).val := by
  have J := Traverse.full hx
  have ha : x-9 ≤ x := by linarith only
  have hb : x ≤ x+9 := by linarith only
  have hi : Tiles (net u A.val) (x-9) (x+9) := Tiles.integral ((saved_pay u hc).interval _ _)
  have hr : u.ρ ∈ Icc half.val half.val := by rw [half_eq,hu]; exact left_mem_Icc.mpr le_rfl
  have near {a b : ℝ} (hj : Swing.Span x a b) (he : b-a = 9)
      (ht : ∀ z ∈ Icc a b, |z| ≤ 9.02) := Height.weight_ok (D₀:=Fr.nat 9) hj
    (Bool.and_eq_true_iff.mp hg).1 hr hc (by simpa using he) (fun z hz => by
      exact (ht z hz).trans (by norm_num [unit_val]))
  have far {a b : ℝ} (hj : Swing.Span x a b) (he : b-a = 9) :=
    Height.weight_ok (D₀:=Fr.nat 9) hj (Bool.and_eq_true_iff.mp hg).2 hr hc
      (by simpa using he) (fun z hz => (hj.bound hz).trans (by norm_num [unit_val]))
  have hl := abs_le.mp (show |x| ≤ 9.02 from hx)
  have hl' := J.toSpan.sub le_rfl ha hb
  have hr' := J.toSpan.sub ha hb le_rfl
  rw [hi le_rfl ha hb le_rfl,weight,Fr.val_add]
  rcases le_total 0 x with hh|hh
  · have he := near hl' (by ring) (fun z hz =>
      abs_le.mpr ⟨by linarith only [hz.1,hh],by linarith only [hz.2,hl.2]⟩)
    linarith only [he,far hr' (by ring)]
  have he := near hr' (by ring) (fun z hz =>
    abs_le.mpr ⟨by linarith only [hz.1,hl.1],by linarith only [hz.2,hh]⟩)
  linarith only [he,far hl' (by ring)]
end Split

end StandardMapModerateThreshold.Units

/-!
## Rational costs for the two ordering arguments
-/

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x z t a b B : ℝ}

open Beam Ripple Swing Vault
open Gauge (Fr unit unit_val sqr)
open Traverse (Chunk Lead)
variable {p : ℝ}
variable {u v : Arm k B}
variable {T H₀ : Fr}

def travel (h t : Fr) :=
  (h+unit 47000*sqr h*(t/Fr.nat 2+unit 20000))*t

def power (h : Fr) := Fr.nat 82*h+Fr.nat 1270*(unit 48700*sqr h)

def price (h : Fr) := Fr.nat 212 + (power half + power h)/unit 890000

def cost (h : Fr) := price h + Fr.nat 36 +
  Fr.nat 2*(travel half (Fr.nat 18)+travel h (Fr.nat 18))

def count (h t : Fr) := Fr.nat 4*(travel half t+travel h t)+Fr.nat 3

def fees (h t c p : Fr) :=
  (p+unit 81500*cost h)/(Fr.nat 1550*c) +
  unit 407500*(unit 47200*sqr half/(Fr.nat 1550*sqr c)+
    unit 47200*sqr h/(Fr.nat 1550*sqr c))*t

def swing (h t : Fr) := unit 407500*(unit 197080000+count h t)+unit 124043*unit 394160000

def lead (h t : Fr) := unit 1063086*count h t

def leads (h t : Fr) : Bool :=
  decide (h ≤ unit 280000) && decide (0 < low half half (radius t)) &&
  decide (unit 1160000*high h (radius t) ≤ low half half (radius t))

theorem travel_eq (h t : Fr) : (travel h t).val = Traverse.travel h.val t.val := by
  norm_num [travel,Traverse.travel,unit_val]

theorem power_eq (h : Fr) : (power h).val = Traverse.power h.val := by
  norm_num [power,Traverse.power,unit_val]

theorem price_eq (h : Fr) : (price h).val = Traverse.price h.val := by
  norm_num [price,power_eq,half_eq,Traverse.price,unit_val]

theorem cost_eq (h : Fr) : (cost h).val = Traverse.cost h.val := by
  norm_num [cost,price_eq,travel_eq,half_eq,Traverse.cost]

theorem count_eq (h t : Fr) : (count h t).val = Traverse.count h.val t.val := by
  norm_num [count,travel_eq,half_eq,Traverse.count]

theorem fees_eq (h t c p : Fr) :
    (fees h t c p).val = Traverse.costAt h.val t.val c.val p.val := by
  norm_num [fees,cost_eq,half_eq,Traverse.costAt,unit_val]

theorem swing_eq (h t : Fr) : (swing h t).val = Traverse.swing h.val t.val := by
  norm_num [swing,count_eq,Traverse.swing,unit_val]

theorem lead_eq (h t : Fr) : (lead h t).val = 1.063086 * Traverse.count h.val t.val := by
  norm_num [lead,count_eq,unit_val]

theorem leads_ok (J : Chunk x a b) (hu : u.ρ = 0.5) (hv : v.ρ ≤ H₀.val)
    (ht : b-a = T.val) (he : leads H₀ T) : Lead u v a b := by
  simp only [leads,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨h,hp⟩,hl⟩ := he
  have hd := Fr.le.mp h
  have hs := Fr.le.mp hl
  rw [Fr.val_mul,low_eq hp,high_eq,half_eq,radius_eq] at hs
  refine ⟨hu,hv.trans (hd.trans (by norm_num [unit_val])),?_⟩
  intro z hz
  have ha := J.span _ hz
  rw [ht] at ha
  have h₁ := (Traverse.band u (J.bound hz) hu.le hu.ge ha).1
  have h₂ := (Traverse.band v (J.bound hz) hv le_rfl ha).2
  rw [show (unit 1160000).val = 1.16 by norm_num [unit_val]] at hs
  exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 1.16)).trans (hs.trans h₁)

end StandardMapModerateThreshold.Units
