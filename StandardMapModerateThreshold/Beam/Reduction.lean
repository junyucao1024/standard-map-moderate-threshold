module

public import StandardMapModerateThreshold.Beam.Test
public import StandardMapModerateThreshold.Expansion.Pull

/-!
# An exclusion test in rescaled coordinates
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a r L s B J : ℝ} {i : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Steer (base_rule)

variable {h : ℕ} {v : ℝ}
open Expansion (change)

variable {c : ℕ → ℝ}
open Decay (label)
open Slope (mesh)

variable {w f e : ℝ}

def fuzz (k : ℝ) := 2540 * pw (base k) (-4.5)

theorem fuzz_pos (k : ℝ) : 0 < fuzz k := mul_pos (by norm_num) (pw_pos _ _)

theorem fuzz_small (hk : 1550 ≤ K k) : fuzz k ≤ 6.2e-9 := by
  have h := spacing_small (base_rule hk)
  rw [spacing] at h
  rw [fuzz]
  linarith only [h]

theorem patch_eq (x : ℝ) : patch x = Icc (x-9) (x+9) := by
  ext t
  change |t-x| ≤ _ ↔ _
  rw [abs_le,mem_Icc]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem patch_meas (x : ℝ) : MeasurableSet (patch x) := by rw [patch_eq]; exact measurableSet_Icc
theorem patch_fin (x : ℝ) : volume (patch x) ≠ ∞ := by rw [patch_eq]; finiteness
theorem patch_length (x : ℝ) : volume.real (patch x) = 18 := by
  rw [patch_eq,volume_real_Icc,max_eq_left (by norm_num)]
  norm_num

def Gap (u v : Arm k B) (a x : ℝ) :=
  ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ patch x ∧ 0.65 ≤ volume.real G ∧
    ∀ t ∈ G, ∀ s ∈ patch x, Hit u v a s → fuzz k < |t-s|

def Regime (U r : ℝ) :=
  (1 ≤ U ∧ r ≤ 0.225*U-0.125) ∨ (U = 0.5 ∧ 0.05 ≤ r)

def Exclusion (k : ℝ) := ∀ {B : ℝ} (u v : Arm k B) (a x : ℝ),
  Regime u.ρ v.ρ → v.ρ ≤ u.ρ → Centered x → Gap u v a x

theorem Gap.swap {u v : Arm k B} (h : Gap u v a x) : Gap v u a x := by
  obtain ⟨G,hG,hg,hv,he⟩ := h
  exact ⟨G,hG,hg,hv,fun t ht s hs hh => he t ht s hs (by obtain ⟨r,s,hr,hs,ht⟩ := hh; exact ⟨s,r,(add_comm ..).trans hr,ht,hs⟩)⟩

def edge (k x : ℝ) := Icc (x-9) (x-9+fuzz k) ∪
  Icc (x+9-fuzz k) (x+9)

theorem edge_meas (k x : ℝ) : MeasurableSet (edge k x) :=
  measurableSet_Icc.union measurableSet_Icc

theorem edge_le (k : ℝ) (x : ℝ) :
    volume.real (edge k x) ≤ 2*fuzz k := by
  apply (measureReal_union_le _ _).trans
  rw [volume_real_Icc,volume_real_Icc,add_sub_cancel_left,sub_sub_cancel,
    max_eq_left (fuzz_pos k).le,two_mul]

theorem edge_mem (ht : t ∈ patch x) (hs : s ∉ patch x) (he : |t-s| ≤ fuzz k) :
    t ∈ edge k x := by
  rw [patch_eq] at ht hs
  have hh := abs_le.mp he
  by_cases ha : x-9 ≤ s
  · have hh' := lt_of_not_ge (fun h => hs ⟨ha,h⟩)
    exact Or.inr ⟨by linarith only [hh.1,hh'],ht.2⟩
  exact Or.inl ⟨ht.1,by linarith only [hh.2,ha]⟩

theorem Gap.paid {u v : Arm k B} (h : Gap u v a x) :
    ∃ S : Set ℝ, MeasurableSet S ∧ volume S ≠ ∞ ∧ volume.real S ≤ 0.96395*18 ∧
      ∀ t ∈ patch x, ∀ s, |t-s| ≤ fuzz k → (s ∈ patch x → Hit u v a s) → t ∈ S := by
  obtain ⟨G,hG,hg,hv,he⟩ := h
  refine ⟨(patch x \ G) ∪ edge k x,((patch_meas _).diff hG).union (edge_meas _ _),?_,?_,?_⟩
  · apply measure_union_ne_top
    · exact measure_ne_top_of_subset sdiff_subset (patch_fin x)
    rw [edge]
    apply measure_union_ne_top <;> finiteness
  · apply (measureReal_union_le _ _).trans
    rw [measureReal_sdiff hg hG (patch_fin _),patch_length]
    linarith only [hv,edge_le k x,fuzz_small u.hi]
  intro t ht s hs hh
  by_cases hz : s ∈ patch x
  · exact Or.inl ⟨ht,fun h => hs.not_gt (he t h s hz (hh hz))⟩
  exact Or.inr (edge_mem ht hz hs)

def Transport (y w e f : ℝ) (p : ℝ → Prop) :=
    ∀ s, y ∈ Icc (s-e) (s+w+e) →
    ∃ J : ℝ → ℝ, Pay J ∧ (∫ t in Ico s (s+w), J t) ≤ (0.964-f)*w ∧
      ∀ z, p z → ∀ t ∈ Ico s (s+w), |t-z| ≤ f*w+e → 1 ≤ J t

theorem transport (u v : Arm k B) (p : ℝ → Prop)
    (h : ∀ x, Centered x → Gap u v a x)
    (hw : B*w = 18) (he : B*e ≤ fuzz k)
    (hf : f ≤ 0.00001) (hf' : B*(f*w+e) ≤ fuzz k)
    (ht : ∀ z, p z → Hit u v a (B*(z-y))) :
    Transport y w e f p := by
  intro s hs
  let c := B*(s-y)+9
  have hc : Centered c := by
    have hh := le_trans he (fuzz_small u.hi)
    unfold Centered c
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left hs.1 u.bp.le
    have h₂ := mul_le_mul_of_nonneg_left hs.2 u.bp.le
    constructor <;> linarith only [h₁,h₂,hw,hh]
  obtain ⟨S,hS,hs',h₁,h₂⟩ := (h c hc).paid
  let g := S.indicator (1 : ℝ → ℝ)
  have hg : Pay g := (pay_const zero_le_one).ind hS
  refine ⟨fun t => g (B*(t-y)),hg.comp (p := fun t => B*(t-y)) (by fun_prop),?_,?_⟩
  · apply le_of_mul_le_mul_left _ u.bp
    apply (Expansion.scaled_image hS hs' u.bp y s w).trans
    rw [mul_left_comm B,hw]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hf]) (by norm_num))
  intro z hz t ht' hn
  have h₃ : B*(t-y) ∈ patch c := by
    rw [patch_eq]
    unfold c
    have hq := mul_le_mul_of_nonneg_left ht'.2.le u.bp.le
    have hr := mul_le_mul_of_nonneg_left ht'.1 u.bp.le
    exact ⟨by linarith only [hr],by linarith only [hq,hw]⟩
  have h₄ : |B*(t-y) - B*(z-y)| ≤ fuzz k := by
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos u.bp]
    exact (mul_le_mul_of_nonneg_left hn u.bp.le).trans hf'
  have hx := h₂ _ h₃ _ h₄ (fun _ => ht z hz)
  change 1 ≤ S.indicator (1 : ℝ → ℝ) (B*(t-y))
  rw [indicator_of_mem hx,Pi.one_apply]

theorem length_norm (L t : ℝ) : pw L t * Rhythm.length L t = 18 := by
  rw [Rhythm.length,mul_left_comm,← pw_add,add_neg_cancel,pw_zero,mul_one]

theorem scale_fuzz (hk : 1550 ≤ K k) (ht : t ≤ label i+2211.11) :
    pw (base k) t * (3*mesh (base k) i) ≤ 2 * pw (base k) (-4.5) := by
  have hr := base_rule hk
  rw [mesh,mul_left_comm,← pw_add]
  have he := hr.mono (by linarith only [ht] : t+(-label i-2351) ≤ -1 + -4.5)
  rw [pw_add _ (-1),pw_neg,Rhythm.pw_one hk] at he
  have hm : (M k)⁻¹ ≤ 1/6 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [size_min hk])
  linarith only [he,mul_le_mul_of_nonneg_right hm (pw_pos (base k) (-4.5)).le,
    pw_pos (base k) (-4.5)]

theorem spacing_width (hk : 1550 ≤ K k) (ht : t ≤ label i+2211.11) :
    pw (base k) t * (spacing (base k) * Rhythm.length (base k) t +
      3*mesh (base k) i) ≤ fuzz k := by
  rw [mul_add,mul_left_comm,length_norm,spacing,fuzz]
  linarith only [scale_fuzz hk ht]

end StandardMapModerateThreshold.Beam

/-!
## Sufficient local estimates for the moderate range
-/

namespace StandardMapModerateThreshold.Beam

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y z t a b r s C R B J : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}

open Rhythm Lens
open Glide hiding decay
open Motion hiding tilt
open Slope (exp_div)
open Zoom (coeff)
open Steer (base_rule)
open Expansion (scale0)

variable {h l : ℕ} {v : ℝ}
open Expansion (change)
open Expansion (rapid)
open Decay (label)
open Slope (mesh)
open Trial (matched)
open Later (mirror)

theorem half_power (hk : 1550 ≤ K k) : pw (base k) (high (base k)/2) = ratioLimit k := by
  rw [← sq_eq_sq₀ (pw_pos _ _).le (ratioLimit_pos hk).le,ratioLimit_sq hk,pw_sq,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),pw_high hk]

theorem chosen_speed (hk : 1550 ≤ K k) (hn : n ∈ good (base k) (history k x y j)) :
    rapid k x y (date j n) = pw (base k) (levelAt (history k x y j) (n+1)) := by
  rw [rapid,scale0,← (at_pick hn hk).2,levelAt,history,magnitude hk,date,Nat.add_assoc j,
    Nat.add_assoc]

theorem facing (R : Run hk x y i j) (hh : Slope.tip (coeff k x y) j r) (hn : n < 2193) :
    End (coeff k x y) (date j n+1+1) r := by
  rw [date,Nat.add_assoc j,Nat.add_assoc j]
  exact ends hk R.wide hh (by omega) R.first

theorem arm_range (hk : 1550 ≤ K k) (hn : n ∈ good (base k) (history k x y j))
    (hl : levelAt (history k x y j) n + high (base k) ≤ C)
    (hu : C ≤ levelAt (history k x y j) (n+1) + high (base k)/2) :
    M k * scale0 k x y (date j n) ≤ 3 * pw (base k) C ∧
    pw (base k) C ≤ ratioLimit k * rapid k x y (date j n) := by
  constructor
  · have he := (base_rule hk).mono hl
    rw [pw_add,pw_high hk,levelAt,history,magnitude hk] at he
    rw [scale0,← (at_pick hn hk).1,date]
    linarith only [he]
  rw [chosen_speed hk hn,← half_power hk,mul_comm,← pw_add]
  exact (base_rule hk).mono hu

def chosen (k a b : ℝ) := min (if a ≤ 10*b then a*2 else a) (b*ratioLimit k)

theorem chosen_eq (hk : 1550 ≤ K k) (S T : ℕ → ℝ) (i j : ℕ) :
    pw (base k) (top (base k) S T i j) =
    chosen k (max (pw (base k) (levelAt S (i+1))) (pw (base k) (levelAt T (j+1))))
      (min (pw (base k) (levelAt S (i+1))) (pw (base k) (levelAt T (j+1)))) := by
  have hm := (base_rule hk).mono
  rw [top,hm.map_min,chosen,Rhythm.adjust,pw_add,half_power hk,hm.map_min,hm.map_max]
  split <;> simp only [*,pw_add,exp_div (base_rule hk) (by norm_num : (0:ℝ)<2),
    hm.map_max]

theorem chosen_case (u v : Arm k B) (h : B = chosen k u.V v.V) :
    Regime u.ρ v.ρ := by
  unfold chosen at h
  have hv : 0 < v.V := by
    exact pos_of_mul_pos_right (v.bp.trans_le v.min) (ratioLimit_pos v.hi).le
  by_cases ht : u.V ≤ 10*v.V
  · rw [ite_eq_left ht,min_eq_left (by
      linarith only [mul_le_mul_of_nonneg_left (ratioLimit_min v.hi) hv.le,ht,hv])] at h
    refine Or.inr ⟨(div_eq_iff u.bp.ne').mpr ?_,(le_div_iff₀ v.bp).mpr ?_⟩ <;>
      linarith only [h,ht]
  rw [ite_eq_right ht] at h
  have hp : B ≤ u.V := h.trans_le (min_le_left _ _)
  refine Or.inl ⟨(one_le_div u.bp).mpr hp,?_⟩
  rw [Arm.ρ,Arm.ρ,div_le_iff₀ u.bp,sub_mul,mul_assoc,div_mul_cancel₀ _ u.bp.ne']
  linarith only [hp,ht]

theorem normalize {B : ℝ} (h : Exclusion k) (u v : Arm k B)
    (hb : B = chosen k (max u.V v.V) (min u.V v.V)) (a x : ℝ)
    (hx : Centered x) : Gap u v a x := by
  rcases le_total v.V u.V with h₁|h₁
  · rw [max_eq_left h₁,min_eq_right h₁] at hb
    exact h u v a x (chosen_case u v hb) (div_le_div_of_nonneg_right h₁ u.bp.le) hx
  rw [max_eq_right h₁,min_eq_left h₁] at hb
  exact (h v u a x (chosen_case v u hb) (div_le_div_of_nonneg_right h₁ u.bp.le) hx).swap

theorem Exclusion.local_test (hk : 1550 ≤ K k) (he : Exclusion k) (hK : K k ≤ 10000) : Rhythm.Local hk := by
  intro x t a b y i j l n h hd hy hs h₁ h₂ hh
  obtain ⟨r₁,r₂⟩ := runs hK hd hy hs
  let X := levelAt (history k x y j) (n+1)
  let Y := levelAt (history k x (mirror k x y) l) (h+1)
  let C := pairedHeight k x y j l n h
  let B := pw (base k) C
  have hr := top_range (base_rule hk) hh h₁
  have hl := top_range (base_rule hk) (S:=history k x (mirror k x y) l)
    (T:=history k x y j) (i:=h) (j:=n) ⟨hh.2,hh.1⟩ h₂
  rw [top_symm] at hl
  have hu := arm_range hk h₁ hr.1 hr.2
  have hv := arm_range hk h₂ hl.1 hl.2
  let u : Arm k B := ⟨x,y,date j n,1,abs_one,r₁.entry h₁,hu.1,hu.2⟩
  let v : Arm k B := ⟨x,mirror k x y,date l h,-1,by norm_num,r₂.entry h₂,hv.1,hv.2⟩
  have hb : B = chosen k (max u.V v.V) (min u.V v.V) := by
    have hu : u.V = pw (base k) X := chosen_speed hk h₁
    have hv : v.V = pw (base k) Y := chosen_speed hk h₂
    rw [hu,hv]
    exact chosen_eq hk _ _ _ _
  have hc : C ≤ label i + 2211.11 := (top_bounds r₁.trip r₂.trip h₁ h₂).2
  let P := fun z => z ∈ Ico a b ∧ matched k x j l z
  have hp : B*(3*mesh (base k) i) ≤ fuzz k :=
    (scale_fuzz hk hc).trans (mul_le_mul_of_nonneg_right (by norm_num) (pw_pos _ _).le)
  have ht := transport (y := y) u v P (normalize he u v hb (potential k x))
    (length_norm _ C) hp (by linarith only [spacing_small (base_rule hk)]) (spacing_width hk hc)
  have hm : Transport y (Rhythm.length (base k) C) (3*mesh (base k) i)
      (spacing (base k)) P := by
    apply ht
    intro z hP
    obtain ⟨hz',hz⟩ := hP
    obtain ⟨R,S⟩ := runs hK hd hz' hz
    obtain ⟨r,s,_,_,hr',ht₁,ht₂⟩ := hz.2.2
    have hB : B ≠ 0 := (pw_pos _ _).ne'
    refine ⟨r,s,hr',?_,?_⟩
    · have hq : u.realArg (B*(z-y)) = z := by
        change y + 1*(B*(z-y))/B = z
        rw [one_mul,mul_div_cancel_left₀ _ hB,add_sub_cancel]
      rw [Arm.regular,Arm.tapeAt,hq]
      exact facing R ht₁ (good_spec h₁).1
    have hq : v.realArg (B*(z-y)) = mirror k x z := by
      change mirror k x y + -1*(B*(z-y))/B = mirror k x z
      rw [neg_one_mul,neg_div,mul_div_cancel_left₀ _ hB,mirror,mirror]
      ring
    rw [Arm.regular,Arm.tapeAt,hq]
    exact facing S ht₂ (good_spec h₂).1
  intro s hs'
  obtain ⟨J,hJ,hj,h'⟩ := hm s hs'
  exact ⟨J,hJ,hj,fun z hz hs => h' z ⟨hz,hs⟩⟩

end StandardMapModerateThreshold.Beam
