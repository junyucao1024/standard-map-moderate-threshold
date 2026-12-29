module

public import StandardMapModerateThreshold.Flow.Pull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A finite grid of monotonicity intervals with uniform counting error
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {k z a b : ℝ}

theorem period_V (k x : ℝ) (n : ℤ) : V k (x+n) = V k x := by
  unfold V potential
  rw [show 2*π*(x+n) = 2*π*x+n*(2*π) by ring,cos_add_int_mul_two_pi]

theorem mirror_V (k x : ℝ) : V k (1-x) = V k x := by
  unfold V potential
  rw [show 2*π*(1-x) = 2*π-2*π*x by ring,cos_two_pi_sub]

theorem right_angle (k u : ℝ) : V k (1/4+u) = 2-K k*sin (2*π*u) := by
  unfold V potential K
  rw [show 2*π*(1/4+u) = 2*π*u+π/2 by ring,cos_add_pi_div_two,mul_neg,sub_eq_add_neg]

structure Cut (k z : ℝ) : Prop where
  lo : 0.25 ≤ z
  hi : z ≤ 0.251
  zero : V k z = 0

theorem cut_exists (hk : 1550 ≤ K k) : ∃ z, Cut k z := by
  have h : (0:ℝ) ∈ Icc (V k (1/4+0.001)) (V k (1/4+0)) := by
    rw [right_angle,right_angle]
    have hs := mul_le_sin (x := 2*π*0.001) (by positivity) (by linarith only [pi_pos])
    rw [show 2/π * (2*π*0.001) = 0.004 by field_simp; ring] at hs
    constructor
    · linarith only [mul_le_mul hk hs (by norm_num) (by linarith only [hk])]
    norm_num
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/4+0 ≤ 1/4+0.001)
    (cont_V k).continuousOn h
  exact ⟨z,by linarith only [hz.1],by linarith only [hz.2],he⟩

def edge (z : ℝ) (i : ℤ) :=
  (i:ℝ)/4 + if i%4 = 1 then z-0.25 else if i%4 = 3 then 0.25-z else 0

theorem Cut.edge_near (h : Cut k z) (i : ℤ) :
    edge z i ∈ Icc ((i:ℝ)/4-0.001) (i/4+0.001) := by
  unfold edge
  split_ifs <;> constructor <;> linarith only [h.lo,h.hi]

theorem Cut.rise (h : Cut k z) (i : ℤ) : edge z i < edge z (i+1) := by
  have he := (h.edge_near (i+1)).1
  push_cast at he
  linarith only [he,(h.edge_near i).2]

theorem Cut.on_half {l r u v : ℝ} (e : Arc k l r) (ht : Icc u v ⊆ Icc l r)
    (hz : V k u = 0 ∨ V k v = 0) :
    MonotoneOn (A k) (Icc u v) ∨ AntitoneOn (A k) (Icc u v) := by
  have hh := e.mono.imp (·.mono ht) (·.mono ht)
  rcases hz with h|h
  · left
    intro x hx y hy hxy
    have hu : u ∈ Icc u v := ⟨le_rfl,hx.1.trans hx.2⟩
    unfold A
    rcases hh with hm|hm
    · rw [abs_of_nonneg (h ▸ hm hu hx hx.1 : 0 ≤ V k x),abs_of_nonneg (h ▸ hm hu hy hy.1 : 0 ≤ V k y)]
      exact hm hx hy hxy
    rw [abs_of_nonpos (h ▸ hm hu hx hx.1 : V k x ≤ 0),abs_of_nonpos (h ▸ hm hu hy hy.1 : V k y ≤ 0)]
    exact neg_le_neg (hm hx hy hxy)
  right
  intro x hx y hy hxy
  have hv : v ∈ Icc u v := ⟨hx.1.trans hx.2,le_rfl⟩
  unfold A
  rcases hh with hm|hm
  · rw [abs_of_nonpos (h ▸ hm hx hv hx.2 : V k x ≤ 0),abs_of_nonpos (h ▸ hm hy hv hy.2 : V k y ≤ 0)]
    exact neg_le_neg (hm hx hy hxy)
  rw [abs_of_nonneg (h ▸ hm hx hv hx.2 : 0 ≤ V k x),abs_of_nonneg (h ▸ hm hy hv hy.2 : 0 ≤ V k y)]
  exact hm hx hy hxy

theorem shift_mono (n : ℤ) (hm : MonotoneOn (A k) (Icc a b) ∨ AntitoneOn (A k) (Icc a b)) :
    MonotoneOn (A k) (Icc (a+n) (b+n)) ∨ AntitoneOn (A k) (Icc (a+n) (b+n)) := by
  have hs (x : ℝ) (hx : x ∈ Icc (a+n) (b+n)) : x-n ∈ Icc a b :=
    ⟨le_sub_iff_add_le.mpr hx.1,sub_le_iff_le_add.mpr hx.2⟩
  have he (x : ℝ) : A k x = A k (x-n) := by
    unfold A; rw [← period_V k (x-n) n,sub_add_cancel]
  rcases hm with hm|hm
  · left; intro x hx y hy hxy
    rw [he x,he y]; exact hm (hs _ hx) (hs _ hy) (sub_le_sub_right hxy _)
  right; intro x hx y hy hxy
  rw [he x,he y]; exact hm (hs _ hx) (hs _ hy) (sub_le_sub_right hxy _)

theorem edges (n : ℤ) (z : ℝ) :
    edge z (4*n) = 0+n ∧ edge z (4*n+1) = z+n ∧ edge z (4*n+2) = 1/2+n ∧
      edge z (4*n+3) = 1-z+n ∧ edge z (4*n+4) = 1+n := by
  simp only [edge,show 4*n%4 = 0 by omega,show (4*n+1)%4 = 1 by omega,
    show (4*n+2)%4 = 2 by omega,show (4*n+3)%4 = 3 by omega,show (4*n+4)%4 = 0 by omega]
  norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Cut.mono (h : Cut k z) (hk : 1550 ≤ K k) (i : ℤ) :
    MonotoneOn (A k) (Icc (edge z i) (edge z (i+1))) ∨
      AntitoneOn (A k) (Icc (edge z i) (edge z (i+1))) := by
  let n := i / 4
  obtain ⟨h0,h1,h2,h3,h4⟩ := edges n z
  have hh : V k (1-z) = 0 := by rw [mirror_V,h.zero]
  have hz : z ∈ Icc (0:ℝ) (1/2) := ⟨by linarith only [h.lo],by linarith only [h.hi]⟩
  have hh' : 1-z ∈ Icc (1/2:ℝ) 1 := ⟨by linarith only [h.hi],by linarith only [h.lo]⟩
  have hi : i = 4*n ∨ i = 4*n+1 ∨ i = 4*n+2 ∨ i = 4*n+3 := by dsimp [n]; omega
  rcases hi with hi|hi|hi|hi
  · rw [hi,h0,h1]
    exact shift_mono n (on_half (first_arc_above hk) (Icc_subset_Icc le_rfl hz.2) (.inr h.zero))
  · rw [hi,show 4*n+1+1 = 4*n+2 by omega,h1,h2]
    exact shift_mono n (on_half (first_arc_above hk) (Icc_subset_Icc hz.1 le_rfl) (.inl h.zero))
  · rw [hi,show 4*n+2+1 = 4*n+3 by omega,h2,h3]
    exact shift_mono n (on_half (second_arc_above hk) (Icc_subset_Icc le_rfl hh'.2) (.inr hh))
  rw [hi,show 4*n+3+1 = 4*n+4 by omega,h3,h4]
  exact shift_mono n (on_half (second_arc_above hk) (Icc_subset_Icc hh'.1 le_rfl) (.inl hh))

theorem Cut.count (h : Cut k z) (hab : a ≤ b) :
    ∃ (m : ℤ) (n : ℕ), edge z m ≤ a ∧ b ≤ edge z (m+n) ∧
        (n:ℝ) ≤ 4*(b-a+0.502) := by
  let i := ⌊4*(a-0.001)⌋
  let j := ⌊4*(b+0.001)⌋+1
  have hij : i ≤ j := le_trans (Int.floor_mono (by linarith only [hab] :
    4*(a-0.001) ≤ 4*(b+0.001))) (Int.le_add_one le_rfl)
  have h₁ : (i:ℝ) ≤ 4*(a-0.001) := Int.floor_le _
  have h₂ : 4*(a-0.001) < (i:ℝ) + 1 := Int.lt_floor_add_one _
  have h₃ : (j:ℝ) ≤ 4*(b+0.001)+1 := by
    unfold j; push_cast; exact add_le_add (Int.floor_le _) le_rfl
  have h₄ : 4*(b+0.001) < (j:ℝ) := by
    unfold j; push_cast; exact Int.lt_floor_add_one _
  refine ⟨i,(j-i).toNat,by linarith only [h₁,(h.edge_near i).2],?_,?_⟩
  · rw [Int.toNat_of_nonneg (sub_nonneg.mpr hij),add_sub_cancel]
    linarith only [h₄,(h.edge_near j).1]
  rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (sub_nonneg.mpr hij),Int.cast_sub]
  linarith only [h₂,h₃]

variable {S : Set ℝ} {f : ℝ → ℝ} {D : ℝ}

def Quarters (k : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  ∀ T ⊆ S, Window T → (MonotoneOn (A k) T ∨ AntitoneOn (A k) T) →
    (∫ x in T, f x) ≤ D

theorem Cut.total (h : Cut k z) (hk : 1550 ≤ K k) (hw : Window S) (hi : IntegrableOn f S)
    (hq : Quarters k S f D) (m : ℤ) (n : ℕ) (hsub : S ⊆ Ioo (edge z m) (edge z (m+n))) :
    (∫ x in S, f x) ≤ n*D := by
  let p (i : ℕ) := edge z (m+i)
  have hl (i : ℕ) : p i ≤ p (i+1) := by
    unfold p; push_cast; rw [← add_assoc]; exact (h.rise _).le
  have hp : p 0 ≤ p n := monotone_nat_of_le_succ hl (Nat.zero_le n)
  have hi' : Integrable (S.indicator f) := (integrable_indicator_iff hw.op.measurableSet).mpr hi
  have he (u v : ℝ) (h : u ≤ v) :
      (∫ x in u..v, S.indicator f x) = ∫ x in Ioo u v ∩ S, f x := by
    rw [intervalIntegral.integral_of_le h,← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_indicator hw.op.measurableSet]
  have hs : S ⊆ Ioo (p 0) (p n) := by simpa [p] using hsub
  have hall := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n)
    (fun _ _ => hi'.intervalIntegrable)
  rw [he _ _ hp,inter_eq_self_of_subset_right hs] at hall
  rw [← hall]
  apply le_trans (Finset.sum_le_sum (g := fun _ => D) ?_) (by simp)
  intro i _
  rw [he _ _ (hl i)]
  apply hq _ inter_subset_right ((window_Ioo _ _).inter hw)
  have hs' : Ioo (p i) (p (i+1)) ∩ S ⊆ Icc (edge z (m+i)) (edge z (m+i+1)) := by
    unfold p; push_cast; rw [← add_assoc]
    exact inter_subset_left.trans Ioo_subset_Icc_self
  exact (h.mono hk (m+i)).imp (·.mono hs') (·.mono hs')

def span (S : Set ℝ) (δ : ℝ) := volume.real S + δ

theorem Quarters.interval (hq : Quarters k S f D) (hk : 1550 ≤ K k) (hw : Window S)
    (hi : IntegrableOn f S) (hd : 0 ≤ D) {δ : ℝ} (hed : 0.502 ≤ δ) :
    (∫ x in S, f x) ≤ 4 * D * span S δ := by
  obtain ⟨z,hz⟩ := cut_exists hk
  obtain ⟨u,v,huv,rfl⟩ := hw.as_interval
  obtain ⟨m,n,hm,hn,hl⟩ := hz.count huv
  apply (hz.total hk hw hi hq m n (Ioo_subset_Ioo hm hn)).trans
  unfold span
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr huv),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hl.trans (by linarith only [hed])) hd

theorem Quarters.period (hq : Quarters k (Ioo 0 1) f D) (hk : 1550 ≤ K k)
    (hi : IntegrableOn f (Ioo 0 1)) :
    (∫ x in Ioo 0 1, f x) ≤ 4 * D := by
  obtain ⟨z,hz⟩ := cut_exists hk
  have h := hz.total hk (window_Ioo _ _) hi hq 0 4 (by norm_num [edge])
  norm_num at h
  exact h

variable {s r t C R B δ : ℝ} {g G : ℝ → ℝ} {F : Point → ℝ} {P : Set ℝ}

def Cost (k : ℝ) (S : Set ℝ) (δ : ℝ) :=
  ∀ (f : ℝ → ℝ) {D : ℝ}, 0 ≤ D → IntegrableOn f S → Quarters k S f D →
    (∫ x in S, f x) ≤ 4 * D * span S δ

theorem cost (hk : 1550 ≤ K k) (hw : Window S) (hd : 0.502 ≤ δ) : Cost k S δ :=
  fun _ _ hD hi hq => hq.interval hk hw hi hD hd

theorem cost_period (hk : 1550 ≤ K k) : Cost k (Ioo 0 1) 0 := by
  intro f D _ hi hq
  simpa [span] using hq.period hk hi

theorem send_le (h : Ticket P a B G) (hs : 0 ≤ s) (hsa : s < a) (hr : 1 ≤ r)
    (hw : Window S) (hg : Graph s S g) (hco : Cost k S δ)
    (ht : 1/(a-s) ≤ t) (hf : Pay F) (hb : Bound t F C R) (hc : 0 ≤ C) (hR : 0 ≤ R) :
    (∫ x in S, send k r P G F (x,g x)) ≤
      C * (∫ x in S, toll k r P G s x) + 4 * (B/(a-s)*R) * span S δ := by
  have hn := mul_nonneg (div_nonneg h.cap (sub_nonneg.mpr hsa.le)) hR
  have he := hco _ hn (h.drift_int hs hsa hw hg hf k r C)
    (fun T hT hw' hm => branch h hs hsa hr hw' (hg.sub hT) hm ht hf hb hc)
  have hi := graph_int hw hg (h.pay hf k r)
  have hj := (h.fee hs hsa k r).int_on hw.vol
  unfold drift at he
  rw [integral_sub hi (Integrable.const_mul hj C), integral_const_mul] at he
  exact sub_le_iff_le_add'.mp he

end StandardMapModerateThreshold.Flow

/-!
## A density bound on lifted intervals from the derivative of the potential
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {k r D J x a b δ : ℝ} {S P : Set ℝ} {f g : ℝ → ℝ}

theorem potential_fiber (hk : 0 < K k) (v : ℝ) : {x | V k x = v}.Countable := by
  rcases ({x | V k x = v} : Set ℝ).eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he]; exact countable_empty
  apply ((countable_range (fun n : ℤ => (n:ℝ)+z)).union
    (countable_range (fun n : ℤ => (n:ℝ)-z))).mono
  intro x hx
  have he : V k z = V k x := (show V k z = v from hz).trans (show V k x = v from hx).symm
  have hc := mul_left_cancel₀ hk.ne' (add_left_cancel (a := (2:ℝ)) he)
  obtain ⟨n,hn|hn⟩ := cos_eq_cos_iff.mp hc
  · exact .inl ⟨n,mul_left_cancel₀ (show 2*π ≠ 0 by positivity) (by linarith only [hn])⟩
  exact .inr ⟨n,mul_left_cancel₀ (show 2*π ≠ 0 by positivity) (by linarith only [hn])⟩

theorem rad_pos (hk : 1550 ≤ K k) (hr : 0 < r) : ∀ᵐ x, 0 < rad k r x := by
  filter_upwards [(potential_fiber (k := k) (by linarith only [hk]) 0).ae_notMem volume] with x hx
  exact div_pos (abs_pos.mpr hx) hr

theorem slope_rad (hr : 0 < r) (hx : 0 < rad k r x) :
    HasStrictDerivAt (rad k r) (deriv (rad k r) x) x ∧
      |deriv (rad k r) x| = |phiSecond k x|/r := by
  have hv : ContDiff ℝ 1 (V k) := by unfold V potential; fun_prop
  have hd : HasStrictDerivAt (V k) (phiSecond k x) x :=
    hv.contDiffAt.hasStrictDerivAt (hasDerivAt_potential k x) one_ne_zero
  have hz : V k x ≠ 0 := abs_pos.mp ((lt_div_iff₀ hr).mp hx |>.trans_eq' (zero_mul r))
  have hi : ∃ v, HasStrictDerivAt (A k) v x ∧ |v| = |phiSecond k x| := by
    rcases hz.lt_or_gt with h|h
    · exact ⟨_,hd.neg.congr_of_eventuallyEq
        (((cont_V k).continuousAt.eventually (gt_mem_nhds h)).mono fun y hy =>
          (abs_of_neg hy).symm),abs_neg _⟩
    exact ⟨_,hd.congr_of_eventuallyEq
      (((cont_V k).continuousAt.eventually (lt_mem_nhds h)).mono fun y hy =>
        (abs_of_pos hy).symm),rfl⟩
  obtain ⟨v,hdv,hv'⟩ := hi
  have hh : HasStrictDerivAt (rad k r) (v/r) x := hdv.div_const _
  rw [hh.hasDerivAt.deriv,abs_div,abs_of_pos hr,hv']
  exact ⟨hh,rfl⟩

structure Density (k r D J : ℝ) : Prop where
  pos : 0 < D
  scale : 0 < r
  slope : ∀ x, rad k r x ≤ J → 4 ≤ D * (|phiSecond k x|/r)

theorem Density.branch (h : Density k r D J) (hw : Window S)
    (hm : MeasurableSet P) (hp : P ⊆ Ioc 0 J) (hi : IntegrableOn f S)
    (hg : IntegrableOn g P) (hn : ∀ u ∈ P, 0 ≤ g u)
    (hc : ∀ x ∈ S, rad k r x ∈ P)
    (he : ∀ x ∈ S, f x ≤ g (rad k r x)) :
    (∫ x in S, f x) ≤ D/4 * (∫ u in P, g u) := by
  have hd (x : ℝ) (hx : x ∈ S) := slope_rad h.scale (hp (hc _ hx)).1
  have hs (x : ℝ) (hx : x ∈ S) : 4 ≤ D*|deriv (rad k r) x| := by
    rw [(hd x hx).2]
    exact h.slope x (hp (hc _ hx)).2
  have hj := nonzero_inj hw (fun x hx => (hd x hx).1) (fun x hx hz => by
    have ht := hs x hx; rw [hz,abs_zero,mul_zero] at ht; norm_num at ht)
  have hder (x : ℝ) (hx : x ∈ S) := (hd x hx).1.hasDerivAt.hasDerivWithinAt (s := S)
  have hsub : rad k r '' S ⊆ P := by rintro _ ⟨x,hx,rfl⟩; exact hc x hx
  have hnn : 0 ≤ᵐ[volume.restrict P] g := by
    filter_upwards [ae_restrict_mem hm] with x hx
    exact hn x hx
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hg hnn (Eventually.of_forall fun _ hx => hsub hx))
    (div_nonneg h.pos.le (by norm_num) : 0 ≤ D/4))
  rw [integral_image_eq_integral_abs_deriv_smul hw.op.measurableSet hder hj,← integral_const_mul]
  apply setIntegral_mono_on hi
    (Integrable.const_mul ((integrableOn_image_iff_integrableOn_abs_deriv_smul
      hw.op.measurableSet hder hj g).mp (hg.mono_set hsub)) (D/4)) hw.op.measurableSet
  intro x hx
  rw [smul_eq_mul,← mul_assoc]
  exact (he x hx).trans (le_mul_of_one_le_left (hn _ (hc _ hx)) (by linarith only [hs x hx]))

theorem Density.estimate (h : Density k r D J) (hk : 1550 ≤ K k)
    (_hw : Window S) (hc : Cost k S δ) (ho : P.OrdConnected) (hp : P ⊆ Ioc 0 J)
    (hi : IntegrableOn f S) (hg : IntegrableOn g P) (hn : ∀ u ∈ P, 0 ≤ g u)
    (he : ∀ x ∈ S, rad k r x ∈ P → f x ≤ g (rad k r x))
    (hz : ∀ x ∈ S, 0 < rad k r x → rad k r x ∉ P → f x ≤ 0) :
    (∫ x in S, f x) ≤ (D * ∫ u in P, g u) * span S δ := by
  have h₁ : 0 ≤ ∫ u in P, g u := setIntegral_nonneg ho.measurableSet hn
  rw [show D * (∫ u in P, g u) = 4 * (D/4 * ∫ u in P, g u) by ring]
  refine hc f (mul_nonneg (div_nonneg h.pos.le (by norm_num)) h₁) hi ?_
  intro T ht w hm
  have hn' : MonotoneOn (rad k r) T ∨ AntitoneOn (rad k r) T :=
    hm.imp (fun e _ hx _ hy hxy => div_le_div_of_nonneg_right (e hx hy hxy) h.scale.le)
      (fun e _ hx _ hy hxy => div_le_div_of_nonneg_right (e hx hy hxy) h.scale.le)
  have hme := (rad_cont k r).measurable ho.measurableSet
  have hi' := hi.mono_set ht
  have hl : (∫ x in T, f x) ≤ ∫ x in T ∩ rad k r ⁻¹' P, f x := by
    rw [← setIntegral_indicator hme]
    apply integral_mono_ae hi' (Integrable.indicator hi' hme)
    filter_upwards [ae_restrict_mem w.op.measurableSet,ae_restrict_of_ae (rad_pos hk h.scale)]
      with x hx hx'
    by_cases hu : x ∈ rad k r ⁻¹' P
    · rw [indicator_of_mem hu]
    rw [indicator_of_notMem hu]
    exact hz x (ht hx) hx' hu
  obtain ⟨U,hu,wu,heu⟩ := core (w.lift ho hn') (w.bdd.subset inter_subset_left)
  apply hl.trans
  rw [setIntegral_congr_set heu]
  exact h.branch wu ho.measurableSet hp (hi'.mono_set (hu.trans inter_subset_left)) hg hn
    (fun _ hx => (hu hx).2) (fun x hx => he x (ht (hu hx).1) (hu hx).2)

theorem span_nn (S : Set ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ span S δ :=
  add_nonneg measureReal_nonneg hδ

theorem span_period : span (Ioo 0 1) 0 = 1 := by simp [span]

theorem Density.on_range (h : Density k r D J) (hk : 1550 ≤ K k)
    (hw : Window S) (hc : Cost k S δ) (ha : 0 ≤ a) (hb : b ≤ J)
    (hi : IntegrableOn f S) (hg : IntegrableOn g (Ioc a b)) (hn : ∀ u ∈ Ioc a b, 0 ≤ g u)
    (he : ∀ x ∈ S, rad k r x ∈ Ioc a b → f x ≤ g (rad k r x))
    (hz : ∀ x ∈ S, 0 < rad k r x → rad k r x ∉ Ioc a b → f x ≤ 0) :
    (∫ x in S, f x) ≤ (D * ∫ u in Ioc a b, g u) * span S δ :=
  h.estimate hk hw hc ordConnected_Ioc (Ioc_subset_Ioc ha hb) hi hg hn he hz

theorem density_test {c t : ℝ} (hk : 0 < K k) (hr : 0 < r) (hd : 0 < D)
    (ht : 0 ≤ t) (hc : J * r + 2 ≤ K k * c) (hs : c^2 + t^2 ≤ 1)
    (hD : 4 * r ≤ D * (6.283 * (K k * t))) : Density k r D J := by
  refine ⟨hd,hr,fun x hx => ?_⟩
  have ha : A k x ≤ J*r := (div_le_iff₀ hr).mp hx
  have hcos : |cos (2*π*x)| ≤ c := by
    apply le_of_mul_le_mul_left _ hk
    rw [← abs_of_pos hk,← abs_mul,show K k*cos (2*π*x) = V k x-2 by rw [V_eq]; ring]
    apply (abs_sub _ _).trans
    rw [abs_of_pos hk,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (add_le_add ha le_rfl).trans hc
  have hsin : t ≤ |sin (2*π*x)| := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hcos 2
    rw [sq_abs] at he
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [he,hs,sin_sq_add_cos_sq (2*π*x)]
  rw [second_abs hk,← mul_div_assoc,le_div_iff₀ hr]
  exact hD.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith only [pi_gt_d4]) (mul_le_mul_of_nonneg_left hsin hk.le)
      (mul_nonneg hk.le ht) (by positivity)) hd.le)

def highScale (k : ℝ) := M k / 10000

theorem scale_high (hk : 10000 ≤ K k) : 1 ≤ highScale k := by
  rw [highScale,M_eq]; linarith only [hk]

theorem fine_density (hk : 10000 ≤ K k) :
    Density k (highScale k) 0.000064 400 := by
  apply density_test (c := 0.041) (t := 0.999) (by linarith only [hk])
    (zero_lt_one.trans_le (scale_high hk)) (by norm_num) (by norm_num)
  · rw [highScale,M_eq]; linarith only [hk]
  · norm_num
  rw [highScale,M_eq]; linarith only [hk]

theorem wide_density (hk : 10000 ≤ K k) :
    Density k (highScale k) 0.0000652 2000 := by
  apply density_test (c := 0.201) (t := 0.979) (by linarith only [hk])
    (zero_lt_one.trans_le (scale_high hk)) (by norm_num) (by norm_num)
  · rw [highScale,M_eq]; linarith only [hk]
  · norm_num
  rw [highScale,M_eq]; linarith only [hk]

theorem high_cap (hk : 10000 ≤ K k) (x : ℝ) : rad k (highScale k) x ≤ 10000 := by
  apply (div_le_iff₀ (zero_lt_one.trans_le (scale_high hk))).mpr
  apply (potential_cap (by linarith only [hk]) _).trans
  rw [highScale,M_eq]; linarith

end StandardMapModerateThreshold.Flow

/-!
## Pricing a band of the potential and the reciprocal distortion
-/

namespace StandardMapModerateThreshold.Flow

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Large
open scoped Topology ENNReal

variable {a b k s D J B C L r δ : ℝ} {S : Set ℝ} {G : ℝ → ℝ}

def recip (s u : ℝ) := 1 / (u-s)

theorem recip_int (hs : s < a) (b : ℝ) : IntegrableOn (recip s) (Ioc a b) := by
  apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    fun x hx => (sub_pos.mpr (hs.trans_le hx.1)).ne'

theorem recip_price (hs : s < a) (hab : a ≤ b) {p : ℝ} (hp : b-s ≤ exp p * (a-s)) :
    (∫ u in Ioc a b, recip s u) ≤ p := by
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr (hs.trans_le hab)
  rw [← intervalIntegral.integral_of_le hab]
  unfold recip
  rw [intervalIntegral.integral_comp_sub_right (fun u => 1 / u) s,
    integral_one_div (by rw [uIcc_of_le (sub_le_sub_right hab _)]; exact fun h => h₁.not_ge h.1)]
  exact (log_le_iff_le_exp (div_pos h₂ h₁)).mpr ((div_le_iff₀ h₁).mpr hp)

theorem exp_three : 20 ≤ exp 3 := by
  have h : 2.718 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  rw [show (3:ℝ) = (↑(3:ℕ))*1 by norm_num,exp_natCast_mul]
  exact le_trans (by norm_num : (20:ℝ) ≤ 2.718^3) (pow_le_pow_left₀ (by norm_num) h _)

theorem exp_four : 54 ≤ exp 4 := by
  rw [show (4:ℝ) = 3+1 by norm_num,exp_add]
  exact le_trans (by norm_num : (54:ℝ) ≤ 20*2.7)
    (mul_le_mul exp_three (by linarith only [exp_one_gt_d9]) (by norm_num) (exp_pos _).le)

theorem Ticket.int (h : Ticket (Ioc a b) a B G) : IntegrableOn G (Ioc a b) := by
  apply (h.raw.int_on measure_Ioc_lt_top.ne).congr_fun _ measurableSet_Ioc
  exact fun u hu => indicator_of_mem hu _

theorem Ticket.rate_int (h : Ticket (Ioc a b) a B G) (hs : 0 ≤ s) (hsa : s < a) :
    IntegrableOn (rate G s) (Ioc a b) := by
  apply ((h.rated hs hsa).int_on measure_Ioc_lt_top.ne).congr_fun _ measurableSet_Ioc
  exact fun u hu => indicator_of_mem hu _

theorem Ticket.rate_price (h : Ticket (Ioc a b) a B G) (hs : 0 ≤ s) (hsa : s < a)
    (hab : a ≤ b) (hp : b-s ≤ 20*(a-s)) {I : ℝ} (hg : (∫ u in Ioc a b, G u) ≤ I) :
    (∫ u in Ioc a b, rate G s u) ≤ I + B*(2*s)*3 := by
  have hi := recip_int hsa b
  have he := recip_price hsa hab
    (hp.trans (mul_le_mul_of_nonneg_right exp_three (sub_nonneg.mpr hsa.le)))
  have hc := mul_nonneg h.cap (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs)
  calc
    _ ≤ ∫ u in Ioc a b, (G u + B*(2*s)*recip s u) := by
      apply setIntegral_mono_on (h.rate_int hs hsa)
        (Integrable.add h.int (Integrable.const_mul hi _)) measurableSet_Ioc
      intro u hu
      unfold rate extra recip
      rw [mul_add,mul_one,Pi.add_apply,mul_assoc B,mul_one_div]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.price u hu).2
        (div_nonneg (by positivity) (sub_nonneg.mpr (hsa.trans hu.1).le)))
    _ ≤ _ := by
      rw [integral_add h.int (Integrable.const_mul hi _),integral_const_mul]
      exact add_le_add hg (mul_le_mul_of_nonneg_left he hc)

def gate (k r : ℝ) (P : Set ℝ) (x : ℝ) := P.indicator (fun _ => (1:ℝ)) (rad k r x)

def baseCost (k r : ℝ) (P : Set ℝ) (G : ℝ → ℝ) (x : ℝ) :=
  P.indicator G (rad k r x)

theorem gate_pay (k r : ℝ) {P : Set ℝ} (hm : MeasurableSet P) : Pay (gate k r P) :=
  ((pay_const zero_le_one).ind hm).comp (rad_cont k r).measurable

theorem Ticket.base_pay {P : Set ℝ} (h : Ticket P a B G) (k r : ℝ) : Pay (baseCost k r P G) :=
  h.raw.comp (rad_cont k r).measurable

theorem Ticket.price_low (h : Ticket (Ioc a b) a B G) (hs : 0 ≤ s) (hsa : s < a)
    (hab : a ≤ b) (hp : b-s ≤ 20*(a-s)) {I : ℝ} (hg : (∫ u in Ioc a b, G u) ≤ I)
    (hd : Density k r D J) (hk : 1550 ≤ K k) (hb : b ≤ J)
    (hw : Window S) (hc : Cost k S δ) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (hn : ∀ u ∈ Ioc a b, L ≤ C * G u) :
    C * (∫ x in S, toll k r (Ioc a b) G s x) ≤
      L * (∫ x in S, gate k r (Ioc a b) x) +
        (D * (C * (I+B*(2*s)*3) - L*(b-a))) * Flow.span S δ := by
  have hi := h.rate_int hs hsa
  have hj := (h.fee hs hsa k r).int_on hw.vol
  have ht := (gate_pay k r (measurableSet_Ioc (a := a) (b := b))).int_on hw.vol
  have hg' : IntegrableOn (fun u => C*rate G s u - L) (Ioc a b) :=
    Integrable.sub (Integrable.const_mul hi C) (integrableOn_const measure_Ioc_lt_top.ne)
  have hf : IntegrableOn (fun x => C*toll k r (Ioc a b) G s x - L*gate k r (Ioc a b) x) S :=
    Integrable.sub (Integrable.const_mul hj C) (Integrable.const_mul ht L)
  have hn' (u : ℝ) (hu : u ∈ Ioc a b) : 0 ≤ C*rate G s u - L := by
    apply sub_nonneg.mpr
    apply (hn u hu).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact le_mul_of_one_le_right (h.price _ hu).1 (le_add_of_nonneg_right
      (div_nonneg (by positivity) (sub_nonneg.mpr (hsa.trans hu.1).le)))
  have hh := hd.on_range hk hw hc (hs.trans hsa.le) hb hf hg' hn' (by
    intro x _ hx; simp [toll,gate,hx]) (by
    intro x _ _ hx; simp [toll,gate,hx])
  rw [integral_sub (Integrable.const_mul hj C) (Integrable.const_mul ht L),
    integral_const_mul,integral_const_mul,integral_sub (Integrable.const_mul hi C)
      (integrableOn_const measure_Ioc_lt_top.ne),integral_const_mul,setIntegral_const,
    smul_eq_mul,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),mul_comm _ L] at hh
  apply sub_le_iff_le_add'.mp
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (h.rate_price hs hsa hab hp hg) hC) _)
      hd.pos.le) (span_nn _ hδ))

theorem Ticket.low_mass (h : Ticket (Ioc a b) a B G)
    (hd : Density k r D J) (hk : 1550 ≤ K k) (ha : 0 ≤ a) (hb : b ≤ J)
    (hw : Window S) (hc : Cost k S δ) :
    (∫ x in S, baseCost k r (Ioc a b) G x) ≤ (D * ∫ u in Ioc a b, G u) * Flow.span S δ :=
  hd.on_range hk hw hc ha hb ((h.base_pay k r).int_on hw.vol) h.int
    (fun u hu => (h.price _ hu).1) (by intro x _ hx; simp [baseCost,hx])
    (by intro x _ _ hx; simp [baseCost,hx])

theorem Ticket.toll_difference (h : Ticket (Ioi a) a B G) (hs : 0 ≤ s) (hsa : s < a)
    (x : ℝ) (hx : a < rad k r x) :
    toll k r (Ioi a) G s x - baseCost k r (Ioi a) G x ≤ B*(2*s)*recip s (rad k r x) := by
  rw [toll,baseCost,indicator_of_mem hx,indicator_of_mem hx,rate,extra,recip,
    mul_add,mul_one,add_sub_cancel_left,mul_assoc B,mul_one_div]
  exact mul_le_mul_of_nonneg_right (h.price _ hx).2
    (div_nonneg (by positivity) (sub_nonneg.mpr (hsa.trans hx).le))

theorem Ticket.price_main (h : Ticket (Ioi a) a B G) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {p : ℝ} (hsa : s < a) (hl : 2000-s ≤ exp p*(a-s)) (ha' : a ≤ 2000)
    (hd : Density k r 0.0000652 2000) (hk : 1550 ≤ K k)
    (hw : Window S) (hc : Cost k S δ) (hδ : 0 ≤ δ) :
    (∫ x in S, toll k r (Ioi a) G s x) ≤
      (∫ x in S, baseCost k r (Ioi a) G x) + B*(2*s)*(0.00051+0.0000652*p) * Flow.span S δ := by
  let d := B*(2*s)
  have hp : 0 ≤ d := mul_nonneg h.cap (by positivity)
  have hi := (h.fee hs hsa k r).int_on hw.vol
  have hj := (h.base_pay k r).int_on hw.vol
  have hf : IntegrableOn (fun x => toll k r (Ioi a) G s x - baseCost k r (Ioi a) G x -
      d*0.00051) S := Integrable.sub (Integrable.sub hi hj) (integrableOn_const hw.vol)
  have hg : IntegrableOn (fun u => d*recip s u) (Ioc a 2000) :=
    Integrable.const_mul (recip_int hsa _) d
  have hp' : 0 ≤ d*0.00051 := by positivity
  have he := hd.on_range hk hw hc (hs.trans hsa.le) le_rfl hf hg
    (fun u hu => mul_nonneg hp (one_div_nonneg.mpr (sub_nonneg.mpr (hsa.trans hu.1).le))) (by
      intro x _ hx
      exact (sub_le_self _ hp').trans (h.toll_difference hs hsa x hx.1)) (by
      intro x _ _ hx
      apply sub_nonpos.mpr
      by_cases ht : a < rad k r x
      · have hl : 2000 < rad k r x := lt_of_not_ge fun hl => hx ⟨ht,hl⟩
        apply (h.toll_difference hs hsa x ht).trans
        apply mul_le_mul_of_nonneg_left _ hp
        unfold recip
        rw [div_le_iff₀ (by linarith only [hs',hl] : 0 < rad k r x - s)]
        linarith only [hs',hl]
      simpa [toll,baseCost,ht] using hp')
  have hi' : IntegrableOn (fun x => toll k r (Ioi a) G s x - baseCost k r (Ioi a) G x) S :=
    Integrable.sub hi hj
  rw [integral_sub hi' (integrableOn_const hw.vol),integral_sub hi hj,
    setIntegral_const,smul_eq_mul,integral_const_mul] at he
  have hl' := recip_price hsa ha' hl
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl' hp) (span_nn S hδ)
  change _ ≤ _ + d*(0.00051+0.0000652*p) * Flow.span S δ
  have ht : volume.real S ≤ Flow.span S δ := le_add_of_nonneg_right hδ
  linarith only [he,hr,mul_le_mul_of_nonneg_left ht hp]

theorem Ticket.price_high (h : Ticket (Ioi a) a B G) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : 40 ≤ a) (ha' : a ≤ 2000)
    (hd : Density k r 0.0000652 2000) (hk : 1550 ≤ K k)
    (hw : Window S) (hc : Cost k S δ) (hδ : 0 ≤ δ) :
    (∫ x in S, toll k r (Ioi a) G s x) ≤
      (∫ x in S, baseCost k r (Ioi a) G x) + B*(2*s)*0.0008 * Flow.span S δ := by
  have hsa : s < a := by linarith only [ha,hs']
  have hl : 2000-s ≤ exp 4*(a-s) := le_trans (by linarith only [ha,hs'] :
    2000-s ≤ 54*(a-s)) (mul_le_mul_of_nonneg_right exp_four (sub_nonneg.mpr hsa.le))
  refine (h.price_main hs hs' hsa hl ha' hd hk hw hc hδ).trans ?_
  have hp := mul_nonneg h.cap (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs)
  linarith only [mul_nonneg hp (span_nn S hδ)]

end StandardMapModerateThreshold.Flow
