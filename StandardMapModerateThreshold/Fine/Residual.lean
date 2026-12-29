module

public import StandardMapModerateThreshold.Flow.Errors

/-!
# A single change of monotonicity on short intervals
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Fine

open Real Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z a b : ℝ} {i n : ℕ}

def unit (k : ℝ) := M k / 1554

theorem unit_large (hk : 1550 ≤ K k) : 1 ≤ unit k := by
  unfold unit
  rw [M_eq]
  linarith only [hk]

theorem unit_pos (hk : 1550 ≤ K k) : 0 < unit k := zero_lt_one.trans_le (unit_large hk)

theorem unit_compare (hk : 1550 ≤ K k) : 1550*unit k ≤ K k ∧ K k ≤ 1554*unit k := by
  unfold unit
  rw [M_eq]
  constructor <;> linarith only [hk]

theorem modulus_lip (hk : 1550 ≤ K k) (x y : ℝ) :
    |rad k (unit k) x - rad k (unit k) y| ≤ 9800*|x-y| := by
  rw [rad,rad,← sub_div,abs_div,abs_of_pos (unit_pos hk),div_le_iff₀ (unit_pos hk)]
  have hp : 0 < K k := by linarith only [hk]
  have he : Charts.Γ k ≤ 9800*unit k := by
    unfold Charts.Γ
    linarith only [hp,(unit_compare hk).2,mul_le_mul_of_nonneg_right pi_lt_d4.le hp.le]
  rw [mul_right_comm]
  exact ((abs_abs_sub_abs_le_abs_sub _ _).trans (V_lip hp x y)).trans
    (mul_le_mul_of_nonneg_right he (abs_nonneg _))

theorem bracket (h : Cut k z) (hab : b-a ≤ 0.125) :
    ∃ i : ℤ, edge z i ≤ a ∧ b ≤ edge z (i+1+1) := by
  let i := ⌊4*(a-0.001)⌋
  have h₁ : (i:ℝ) ≤ 4*(a-0.001) := Int.floor_le _
  have h₂ : 4*(a-0.001) < (i:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨i,by linarith only [h₁,(h.edge_near i).2],?_⟩
  have h₃ := (h.edge_near (i+1+1)).1
  push_cast at h₃
  linarith only [h₂,h₃,hab]

theorem dichotomy (h : Cut k z) (hk : 1550 ≤ K k) (i : ℤ) :
    rad k (unit k) (edge z i) = 0 ∨ 1548 ≤ rad k (unit k) (edge z i) := by
  let n := i / 4
  obtain ⟨h0,h1,h2,h3,_⟩ := edges n z
  have hi : i = 4*n ∨ i = 4*n+1 ∨ i = 4*n+2 ∨ i = 4*n+3 := by dsimp [n]; omega
  unfold rad A
  rcases hi with hi|hi|hi|hi
  · right
    rw [hi,h0,period_V,V_eq,le_div_iff₀ (unit_pos hk)]
    simp only [mul_zero,cos_zero,mul_one]
    exact le_trans (by linarith only [(unit_compare hk).1,unit_large hk]) (le_abs_self _)
  · left; rw [hi,h1,period_V,h.zero,abs_zero,zero_div]
  · right
    rw [hi,h2,period_V,V_eq,le_div_iff₀ (unit_pos hk),show 2*π*(1/2)=π by ring,cos_pi]
    exact le_trans (by linarith only [(unit_compare hk).1,unit_large hk]) (neg_le_abs _)
  left; rw [hi,h3,period_V,mirror_V,h.zero,abs_zero,zero_div]

variable {S : Set ℝ} {f : ℝ → ℝ}

theorem split (hi : IntegrableOn f (Ioo a b)) (ha : a ≤ x) (hb : x ≤ b) :
    (∫ z in Ioo a b, f z) = (∫ z in Ioo a x, f z) + ∫ z in Ioo x b, f z := by
  have hint : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hb)).mpr
      (by unfold IntegrableOn; rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hi)
  simp only [setIntegral_congr_set (Ioo_ae_eq_Ioc (α := ℝ)),
    ← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb,
    ← intervalIntegral.integral_of_le (ha.trans hb)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by simpa [uIcc_of_le ha,uIcc_of_le (ha.trans hb)] using Icc_subset_Icc le_rfl hb))
    (hint.mono_set (by simpa [uIcc_of_le hb,uIcc_of_le (ha.trans hb)] using Icc_subset_Icc ha le_rfl))).symm

def Mono (k : ℝ) (S : Set ℝ) := MonotoneOn (A k) S ∨ AntitoneOn (A k) S

theorem Mono.sub {T : Set ℝ} (h : Mono k S) (ht : T ⊆ S) : Mono k T :=
  h.imp (·.mono ht) (·.mono ht)

theorem short_cases (hk : 1550 ≤ K k) (h : b-a ≤ 0.125) :
    Mono k (Ioo a b) ∨ ∃ x ∈ Ioo a b, Mono k (Ioo a x) ∧ Mono k (Ioo x b) ∧
      (rad k (unit k) x = 0 ∨ ∀ y ∈ Ioo a b, 320 ≤ rad k (unit k) y) := by
  obtain ⟨z,hz⟩ := cut_exists hk
  obtain ⟨i,hi,hj⟩ := bracket hz h
  have hl : Mono k (Icc (edge z i) (edge z (i+1))) := hz.mono hk _
  have hr : Mono k (Icc (edge z (i+1)) (edge z (i+1+1))) := hz.mono hk _
  rcases lt_or_ge a (edge z (i+1)) with ha|ha
  · rcases lt_or_ge (edge z (i+1)) b with hb|hb
    · refine .inr ⟨_,⟨ha,hb⟩,hl.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc hi le_rfl)),
        hr.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hj)),?_⟩
      apply (dichotomy hz hk (i+1)).imp_right
      intro he y hy
      have hd : |(edge z (i+1)) - y| ≤ 0.125 := abs_le.mpr
        ⟨by linarith only [ha,hy.2,h],by linarith only [hb,hy.1,h]⟩
      linarith only [he,(abs_le.mp ((modulus_lip hk _ _).trans
        (mul_le_mul_of_nonneg_left hd (by norm_num)))).2]
    exact .inl (hl.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc hi hb)))
  exact .inl (hr.sub (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hj)))

end StandardMapModerateThreshold.Fine

/-!
## Returning the unused part of a band across a critical point
-/

namespace StandardMapModerateThreshold.Fine

open Real Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {k x y z a b : ℝ} {n l : ℕ}
variable {S : Set ℝ} {f : ℝ → ℝ} {D R C J : ℝ}

structure LocalCost (k : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (D R C J : ℝ) : Prop where
  single : Quarters k S f D
  high : ∀ T ⊆ S, Window T → Mono k T → (∀ x ∈ T, 320 ≤ rad k (unit k) x) →
    (∫ x in T, f x) ≤ R/2
  low : ∀ x ∈ S, rad k (unit k) x ≤ J → f x ≤ -C
  pos : 0 ≤ C
  cut : 0 ≤ J
  one : D ≤ R
  two : 2*D - 2*(J/9800)*C ≤ R

theorem LocalCost.sub (h : LocalCost k S f D R C J) {T : Set ℝ} (ht : T ⊆ S) :
    LocalCost k T f D R C J :=
  ⟨fun U hu => h.single U (hu.trans ht),fun U hu => h.high U (hu.trans ht),
   fun x hx => h.low x (ht hx),h.pos,h.cut,h.one,h.two⟩

theorem LocalCost.center (h : LocalCost k (Ioo a b) f D R C J)
    (hk : 1550 ≤ K k) (hi : IntegrableOn f (Ioo a b))
    (ha : a < x) (hb : x < b) (hl : Mono k (Ioo a x)) (hr : Mono k (Ioo x b))
    (hz : rad k (unit k) x = 0) :
    (∫ z in Ioo a b, f z) ≤ R := by
  let l := max a (x-J/9800)
  let u := min b (x+J/9800)
  have hla : a ≤ l := le_max_left _ _
  have hlx : l ≤ x := max_le ha.le (by linarith only [h.cut])
  have hxu : x ≤ u := le_min hb.le (by linarith only [h.cut])
  have hub : u ≤ b := min_le_left _ _
  have hlu := hlx.trans hxu
  have hbu := Ioo_subset_Ioo hla le_rfl (b₁ := b)
  have hb' := hi.mono_set hbu
  have h₁ := Ioo_subset_Ioo (le_refl a) (hlx.trans hb.le)
  have h₂ := Ioo_subset_Ioo hla hub
  have h₃ := Ioo_subset_Ioo (ha.le.trans hxu) (le_refl b)
  have he : (∫ y in Ioo l u, f y) ≤ -(u-l)*C := by
    have hm (y : ℝ) (hy : y ∈ Ioo l u) : f y ≤ -C := by
      apply h.low _ (h₂ hy)
      have hd : |y-x| ≤ J/9800 := abs_le.mpr
        ⟨by linarith only [(le_max_right a (x-J/9800)).trans hy.1.le],
         by linarith only [hy.2.le.trans (min_le_right b (x+J/9800))]⟩
      have hh := (abs_le.mp (modulus_lip hk y x)).2
      linarith only [hh,hd,hz]
    apply (setIntegral_mono_on (hi.mono_set h₂) (integrableOn_const (window_Ioo l u).vol)
      measurableSet_Ioo hm).trans_eq
    rw [setIntegral_const,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hlu),smul_eq_mul,mul_neg,neg_mul]
  have he' : (∫ y in Ioo l u, f y) ≤ 0 :=
    he.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hlu)) h.pos)
  have hL := h.single _ h₁ (window_Ioo a l) (hl.sub (Ioo_subset_Ioo le_rfl hlx))
  have hR := h.single _ h₃ (window_Ioo u b) (hr.sub (Ioo_subset_Ioo hxu le_rfl))
  rw [split hi hla (hlx.trans hb.le),split hb' hlu hub]
  rcases le_total (x-J/9800) a with ha'|ha'
  · have hzero : (∫ z in Ioo a l, f z) = 0 := by
      rw [show l = a from max_eq_left ha',Ioo_self,setIntegral_empty]
    linarith only [hR,he',h.one,hzero]
  rcases le_total b (x+J/9800) with hb''|hb''
  · have hzero : (∫ z in Ioo u b, f z) = 0 := by
      rw [show u = b from min_eq_left hb'',Ioo_self,setIntegral_empty]
    linarith only [hL,he',h.one,hzero]
  have eq : u-l = 2*(J/9800) := by
    rw [show u = x+J/9800 from min_eq_right hb'',show l = x-J/9800 from max_eq_right ha']
    ring
  rw [eq] at he
  linarith only [hL,hR,he,h.two]

theorem LocalCost.short (h : LocalCost k (Ioo a b) f D R C J)
    (hk : 1550 ≤ K k) (hi : IntegrableOn f (Ioo a b)) (hs : b-a ≤ 0.125) :
    (∫ z in Ioo a b, f z) ≤ R := by
  rcases short_cases hk hs with hu|⟨x,hx,hl,hr,hz|he⟩
  · exact (h.single _ (Subset.refl _) (window_Ioo _ _) hu).trans h.one
  · exact h.center hk hi hx.1 hx.2 hl hr hz
  have h₁ := Ioo_subset_Ioo (le_refl a) hx.2.le
  have h₂ := Ioo_subset_Ioo hx.1.le (le_refl b)
  rw [split hi hx.1.le hx.2.le]
  have hL := h.high _ h₁ (window_Ioo _ _) hl (fun y hy => he y (h₁ hy))
  have hR := h.high _ h₂ (window_Ioo _ _) hr (fun y hy => he y (h₂ hy))
  linarith only [hL,hR]

theorem divide {P : ℝ} (hp : 0 < P) (hi : IntegrableOn f (Ioo a b))
    (hab : a ≤ b) (hr : 0 ≤ R)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x ≤ P → (∫ z in Ioo x y, f z) ≤ R) :
    (∫ z in Ioo a b, f z) ≤ ((b-a)/P+1)*R := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/P)
  have hn' := (div_lt_iff₀ hp).mp hn
  clear hn
  induction n generalizing a with
  | zero => rw [Nat.cast_zero,zero_mul] at hn'; linarith only [hn',hab]
  | succ n ih =>
    rcases le_or_gt (b-a) P with hle|hlt
    · exact (h _ _ le_rfl hab le_rfl hle).trans
        (le_mul_of_one_le_left hr (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hab) hp.le)))
    have ha : a ≤ a+P := le_add_of_nonneg_right hp.le
    have hb : a+P ≤ b := by linarith only [hlt]
    have hi' := hi.mono_set (Ioo_subset_Ioo ha le_rfl)
    rw [split hi ha hb]
    push_cast at hn'
    have hh := ih hi' hb (fun x y hx => h x y (ha.trans hx)) (by linarith only [hn'])
    apply (add_le_add (h _ _ le_rfl ha hb (by linarith only)) hh).trans_eq
    rw [show b-(a+P) = b-a-P by ring,sub_div,div_self hp.ne',sub_add_cancel]
    ring

theorem LocalCost.total (h : LocalCost k S f D R C J)
    (hk : 1550 ≤ K k) (hw : Window S) (hi : IntegrableOn f S) (hr : 0 ≤ R) :
    (∫ z in S, f z) ≤ volume.real S * (8*R) + R := by
  obtain ⟨a,b,hab,rfl⟩ := hw.as_interval
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)]
  apply le_trans _ (show ((b-a)/0.125+1)*R ≤ (b-a)*(8*R)+R by exact le_of_eq (by ring))
  refine divide (by norm_num) hi hab hr (fun x y hx _ hy hxy => ?_)
  have hs := Ioo_subset_Ioo hx hy
  exact (h.sub hs).short hk (hi.mono_set hs) hxy

end StandardMapModerateThreshold.Fine
