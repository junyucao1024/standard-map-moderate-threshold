module

public import StandardMapModerateThreshold.Expansion.EndData

/-!
# The two summands at a matched point
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x s t a r : ℝ} {c d : ℕ → ℝ} {m h : ℕ} {hk : 10000 ≤ K k}

namespace Arm

variable {B : ℝ} (u : Arm k B) {Z : ℂ}

def wave (t : ℝ) := cos (2*π*u.phase t)
def future (t : ℝ) := potential k (phi k (u.phase t) - u.previous t)
def term (t d : ℝ) := u.rate t ^ 2 * (u.wave t + 2/K k + d/K k)

structure Contribution (t d : ℝ) : Prop where
  nz : u.term t d ≠ 0
  coarse : |d| ≤ 2.001
  tight : ∀ a : ℝ, 0 < a → 2+a ≤ |u.future t| → |d| ≤ 0.001 + 1/a

theorem reflected (t : ℝ) :
    u.tapeAt t (u.m+1) = 2 + K k * u.wave t ∧ u.tapeAt t (u.m+1+1) = u.future t := by
  unfold tapeAt future wave phase previous
  rw [coeff_eq,coeff_eq,qn_succ _ _ _ (u.m+1),last_succ]
  rcases eq_or_eq_neg_of_abs_eq u.orient_abs with h|h
  · simp only [h,one_mul,potential,K,true_and]
  simp only [h,neg_one_mul,phi,potential,K,mul_neg,sin_neg,cos_neg]
  constructor
  · trivial
  rw [show ∀ p q r : ℝ, -p + -q - -r = -(p+q-r) by intros; ring,
    mul_neg,cos_neg]

theorem rate_abs (t : ℝ) : |u.rate t| = |speed (u.tapeAt t) (u.m+1)| / B := by
  rw [rate,abs_div,abs_mul,slopeSign_abs,one_mul,abs_of_pos u.bp]

theorem realized (ht : |t| ≤ 1.001*turns k) :
    speed (u.tapeAt t) (u.m+1) ≠ 0 ∧
    |old (u.tapeAt t) (u.m+1)| ≤ 0.001 * |speed (u.tapeAt t) (u.m+1)| := by
  have he := (u.rate_abs t).symm.trans (abs_of_pos (u.rate_pos ht))
  have hf := u.vs_previous ht
  rw [prevRate,abs_div,abs_mul,u.slopeSign_abs,one_mul,abs_of_pos u.bp,← he,
    ← mul_div_assoc] at hf
  rw [old_succ]
  refine ⟨abs_pos.mp ?_,(div_le_div_iff_of_pos_right u.bp).mp hf⟩
  rw [← div_pos_iff_of_pos_right u.bp,he]
  exact u.rate_pos ht

theorem term_eq (t d : ℝ) : u.term t d =
    (speed (u.tapeAt t) (u.m+1))^2/B^2 * ((u.tapeAt t (u.m+1)+d)/K k) := by
  have hk : K k ≠ 0 := ne_of_gt (by linarith only [u.hi])
  rw [term,← sq_abs,u.rate_abs,div_pow,sq_abs,(u.reflected t).1]
  congr 1
  field_simp
  ring

private theorem algebra {K B s c r w : ℝ} (hK : K ≠ 0) (hB : B ≠ 0)
    (he : c*(s*((r-w)*s)) = 1) :
    (K*B^2*r-K*B^2*w) * (s^2/B^2 * (c/K)) = 1 := by
  field_simp
  linear_combination he

theorem summand (ht : |t| ≤ 1.001*turns k)
    (h : Facing (u.tapeAt t) (u.m+1) r) :
    ∃ d : ℝ, u.Contribution t d ∧ K k*B^2*r-u.boundary t = 1/u.term t d := by
  obtain ⟨hn,hv⟩ := u.realized ht
  let d := deviation (u.tapeAt t) (u.m+1) r
  have hs : (K k * B^2 * r - u.boundary t) * u.term t d = 1 := by
    rw [term_eq,boundary]
    apply algebra (by linarith only [u.hi]) u.bp.ne'
    have hl := line_formula k u.x (u.realArg t) r (u.m+1) hn
    rw [tapeAt,← hl]
    exact h.identity hn
  have hd := right_ne_zero_of_mul_eq_one hs
  refine ⟨d,⟨hd,h.coarse hv hn,fun a ha hb => h.tight hv hn ha ?_⟩,(eq_div_iff hd).mpr hs⟩
  rwa [(u.reflected t).2]

variable (v : Arm k B)

def Hit (a t : ℝ) := ∃ d e, u.Contribution t d ∧ v.Contribution t e ∧
  u.residual v a t = 1/u.term t d + 1/v.term t e

theorem hit_swap {a : ℝ} (h : u.Hit v a t) : v.Hit u a t := by
  obtain ⟨d,e,hd,he,h⟩ := h
  refine ⟨e,d,he,hd,?_⟩
  rwa [residual,sub_right_comm,add_comm (1 / _)]

theorem hit {a : ℝ} (ht : |t| ≤ 1.001*turns k)
    (h : Facing (u.tapeAt t) (u.m+1) r)
    (g : Facing (v.tapeAt t) (v.m+1) s) (he : r+s = a) : u.Hit v a t := by
  obtain ⟨d,hd,h₁⟩ := u.summand ht h
  obtain ⟨e,hg,h₂⟩ := v.summand ht g
  refine ⟨d,e,hd,hg,?_⟩
  rw [residual,← he,← h₁,← h₂]
  ring

end Arm

end StandardMapModerateThreshold.Expansion

/-!
## The exclusion needed on one rescaled interval
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x s t a : ℝ} {h : ℕ} {hk : 10000 ≤ K k}
variable {B : ℝ}

def fuzz (k : ℝ) := 12 / M k^2

theorem fuzz_pos (hk : 10000 ≤ K k) : 0 < fuzz k := by
  have := sizeP hk
  unfold fuzz; positivity

theorem fuzz_small (hk : 10000 ≤ K k) : fuzz k ≤ 0.00000012 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) (size_min hk) 2
  rw [fuzz,div_le_iff₀ (by have := sizeP hk; positivity : 0 < M k^2)]
  linarith only [he]

theorem patch_eq (k x : ℝ) : patch k x = Icc (x-turns k/2) (x+turns k/2) := by
  ext t
  change |t-x| ≤ _ ↔ _
  rw [abs_le,mem_Icc]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem patch_meas (k x : ℝ) : MeasurableSet (patch k x) := by rw [patch_eq]; exact measurableSet_Icc
theorem patch_fin (k x : ℝ) : volume (patch k x) ≠ ∞ := by rw [patch_eq]; finiteness
theorem patch_length (hk : 10000 ≤ K k) (x : ℝ) : volume.real (patch k x) = turns k := by
  rw [patch_eq,volume_real_Icc,max_eq_left (by linarith only [turns_pos hk])]
  ring

def Gap (u v : Arm k B) (a x : ℝ) :=
  ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ patch k x ∧ 0.0321 * turns k ≤ volume.real G ∧
    ∀ t ∈ G, ∀ s ∈ patch k x, u.Hit v a s → fuzz k < |t-s|

def Exclusion (k : ℝ) := ∀ {B : ℝ} (u v : Arm k B) (a x : ℝ),
  u.ρ = 1 → Centered k x → Gap u v a x

theorem Gap.swap {u v : Arm k B} (h : Gap u v a x) : Gap v u a x := by
  obtain ⟨G,hG,hg,hv,he⟩ := h
  exact ⟨G,hG,hg,hv,fun t ht s hs hh => he t ht s hs (v.hit_swap u hh)⟩

def edge (k x : ℝ) := Icc (x-turns k/2) (x-turns k/2+fuzz k) ∪
  Icc (x+turns k/2-fuzz k) (x+turns k/2)

theorem edge_meas (k x : ℝ) : MeasurableSet (edge k x) :=
  measurableSet_Icc.union measurableSet_Icc

theorem edge_le (hk : 10000 ≤ K k) (x : ℝ) :
    volume.real (edge k x) ≤ 2*fuzz k := by
  apply (measureReal_union_le _ _).trans
  rw [volume_real_Icc,volume_real_Icc,add_sub_cancel_left,sub_sub_cancel,
    max_eq_left (fuzz_pos hk).le,two_mul]

theorem edge_mem (ht : t ∈ patch k x) (hs : s ∉ patch k x) (he : |t-s| ≤ fuzz k) :
    t ∈ edge k x := by
  rw [patch_eq] at ht hs
  have hh := abs_le.mp he
  by_cases ha : x-turns k/2 ≤ s
  · have hh' := lt_of_not_ge (fun h => hs ⟨ha,h⟩)
    exact Or.inr ⟨by linarith only [hh.1,hh'],ht.2⟩
  exact Or.inl ⟨ht.1,by linarith only [hh.2,ha]⟩

theorem Gap.paid {u v : Arm k B} (h : Gap u v a x) :
    ∃ S : Set ℝ, MeasurableSet S ∧ volume S ≠ ∞ ∧ volume.real S ≤ 0.96791*turns k ∧
      ∀ t ∈ patch k x, ∀ s, |t-s| ≤ fuzz k → (s ∈ patch k x → u.Hit v a s) → t ∈ S := by
  obtain ⟨G,hG,hg,hv,he⟩ := h
  refine ⟨(patch k x \ G) ∪ edge k x,((patch_meas _ _).diff hG).union (edge_meas _ _),?_,?_,?_⟩
  · apply measure_union_ne_top
    · exact measure_ne_top_of_subset sdiff_subset (patch_fin k x)
    rw [edge]
    apply measure_union_ne_top <;> finiteness
  · apply (measureReal_union_le _ _).trans
    rw [measureReal_sdiff hg hG (patch_fin _ _),patch_length u.hi]
    linarith only [hv,edge_le u.hi x,fuzz_small u.hi,turns_min u.hi]
  intro t ht s hs hh
  by_cases hz : s ∈ patch k x
  · exact Or.inl ⟨ht,fun h => hs.not_gt (he t h s hz (hh hz))⟩
  exact Or.inr (edge_mem ht hz hs)

end StandardMapModerateThreshold.Expansion

/-!
## Transport of a single exclusion to the original cell
-/

namespace StandardMapModerateThreshold.Expansion

open Match Later Zoom Decay Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t a : ℝ} {c : ℕ → ℝ} {i h : ℕ} {hk : 10000 ≤ K k}
variable {B w e f : ℝ}

theorem scaled_image {S : Set ℝ} (hs : MeasurableSet S) (hf : volume S ≠ ∞) (hp : 0 < B)
    (y s w : ℝ) :
    B * (∫ t in Ico s (s+w), S.indicator (1 : ℝ → ℝ) (B*(t-y))) ≤ volume.real S := by
  let g := fun t : ℝ => B*(t-y)
  have hv (t : ℝ) : HasDerivWithinAt g B (Ico s (s+w)) t := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [g,mul_one] using! (((hasDerivAt_id' t).sub_const y).const_mul B)
  have hi : InjOn g (Ico s (s+w)) := by
    intro x _ z _ he
    exact sub_left_inj.mp (mul_left_cancel₀ hp.ne' he)
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ico (fun t _ => hv t)
    hi (S.indicator (1 : ℝ → ℝ))
  simp only [abs_of_pos hp,smul_eq_mul,integral_const_mul] at he
  rw [← show _ = B * (∫ t in Ico s (s+w), S.indicator (1 : ℝ → ℝ) (B*(t-y))) from he,
    setIntegral_indicator hs]
  simpa only [Pi.one_def,setIntegral_const,smul_eq_mul,mul_one] using
    measureReal_mono (inter_subset_right (s := g '' Ico s (s+w)) (t := S)) hf

def Transport (y w e f : ℝ) (p : ℝ → Prop) :=
    ∀ s, y ∈ Icc (s-e) (s+w+e) →
    ∃ J : ℝ → ℝ, Pay J ∧ (∫ t in Ico s (s+w), J t) ≤ (0.968-f)*w ∧
      ∀ z, p z → ∀ t ∈ Ico s (s+w), |t-z| ≤ f*w+e → 1 ≤ J t

theorem transport (u v : Arm k B) (p : ℝ → Prop)
    (h : ∀ x, Centered k x → Gap u v a x)
    (hw : B*w = turns k) (he : B*e ≤ fuzz k)
    (hf : f ≤ 0.00001) (hf' : B*(f*w+e) ≤ fuzz k)
    (ht : ∀ z, p z → |B*(z-y)| ≤ 1.001*turns k → u.Hit v a (B*(z-y))) :
    Transport y w e f p := by
  intro s hs
  let c := B*(s-y)+turns k/2
  have hc : Centered k c := by
    have hh := le_trans he (fuzz_small u.hi)
    unfold Centered c
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left hs.1 u.bp.le
    have h₂ := mul_le_mul_of_nonneg_left hs.2 u.bp.le
    constructor <;> linarith only [h₁,h₂,hw,hh,turns_min u.hi]
  obtain ⟨S,hS,hs',h₁,h₂⟩ := (h c hc).paid
  let g := S.indicator (1 : ℝ → ℝ)
  have hg : Pay g := (pay_const zero_le_one).ind hS
  refine ⟨fun t => g (B*(t-y)),hg.comp (p := fun t => B*(t-y)) (by fun_prop),?_,?_⟩
  · apply le_of_mul_le_mul_left _ u.bp
    apply (scaled_image hS hs' u.bp y s w).trans
    rw [mul_left_comm B,hw]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hf]) (turns_pos u.hi).le)
  intro z hz t ht' hn
  have h₃ : B*(t-y) ∈ patch k c := by
    rw [patch_eq]
    unfold c
    have hq := mul_le_mul_of_nonneg_left ht'.2.le u.bp.le
    have hr := mul_le_mul_of_nonneg_left ht'.1 u.bp.le
    exact ⟨by linarith only [hr],by linarith only [hq,hw]⟩
  have h₄ : |B*(t-y) - B*(z-y)| ≤ fuzz k := by
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos u.bp]
    exact (mul_le_mul_of_nonneg_left hn u.bp.le).trans hf'
  have hx := h₂ _ h₃ _ h₄ (fun hm => ht z hz (hc.bound hm))
  change 1 ≤ S.indicator (1 : ℝ → ℝ) (B*(t-y))
  rw [indicator_of_mem hx,Pi.one_apply]

theorem half_power (hk : 10000 ≤ K k) : pw (base k) 0.5 = turns k := by
  rw [← sq_eq_sq₀ (pw_pos _ _).le (turns_pos hk).le,turns_sq hk,pw_sq,
    show (2:ℝ)*0.5=1 by norm_num,Match.pw_one hk]

theorem length_norm (hk : 10000 ≤ K k) (t : ℝ) :
    pw (base k) t * Match.length (base k) t = turns k := by
  rw [Match.length,← pw_add,add_sub_cancel,half_power hk]

theorem price_unit (hk : 10000 ≤ K k) : pw (base k) (-2) = 1/M k^2 := by
  rw [show (-2:ℝ) = -(2*1) by norm_num,pw_neg,← pw_sq,Match.pw_one hk,one_div]

theorem spacing_width (hk : 10000 ≤ K k) (t : ℝ) :
    pw (base k) t * (spacing (base k) * Match.length (base k) t) = 11.5 * (1/M k^2) := by
  rw [mul_left_comm,length_norm hk,Match.spacing,mul_assoc,← half_power hk,← pw_add,
    show (-2.5:ℝ)+0.5 = -2 by norm_num,price_unit hk]

theorem scale_fuzz (hk : 10000 ≤ K k) (ht : t ≤ label i+1511.002) :
    pw (base k) t * (3*mesh (base k) i) ≤ 0.5 * (1/M k^2) := by
  have hr := regime hk
  rw [mesh,mul_left_comm,← pw_add,← price_unit hk]
  have he := hr.mono (by linarith only [ht] : t+(-label i-1523) ≤ -1 + -2)
  rw [pw_add _ (-1),pw_neg,Match.pw_one hk] at he
  have hm : (M k)⁻¹ ≤ 1/6 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [size_min hk])
  linarith only [he,mul_le_mul_of_nonneg_right hm (pw_pos (base k) (-2)).le]

end StandardMapModerateThreshold.Expansion
