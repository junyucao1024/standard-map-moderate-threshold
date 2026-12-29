module

public import StandardMapModerateThreshold.Fine.Residual

/-!
# Counting lattice offsets at a crossing of two lifted graphs
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Seam

open Real Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y s t a b r w p q ε : ℝ} {S T : Set ℝ} {f h : ℝ → ℝ}

theorem count (hf : 0 ≤ a) (u : Finset ℤ)
    (h : ∀ i ∈ u, ∀ j ∈ u, (i:ℝ) - j ≤ a) : (u.card:ℝ) ≤ 1+a := by
  rcases u.eq_empty_or_nonempty with he|hn
  · rw [he,Finset.card_empty,Nat.cast_zero]
    positivity
  let i := u.min' hn
  let j := u.max' hn
  have hi : i ∈ u := Finset.min'_mem _ _
  have hj : j ∈ u := Finset.max'_mem _ _
  have hij : i ≤ j := u.min'_le _ hj
  have hs : u ⊆ Finset.Icc i j := fun n hn' =>
    Finset.mem_Icc.mpr ⟨u.min'_le n hn',u.le_max' n hn'⟩
  have hu : (u.card:ℝ) ≤ (Finset.Icc i j).card := by exact_mod_cast Finset.card_le_card hs
  have he : ((Finset.Icc i j).card:ℝ) = j+1-i := by
    exact_mod_cast Int.card_Icc_of_le i j (by omega)
  linarith only [hu,he,h j hj i hi]

theorem pairs (u : Finset (ℤ × ℤ)) (p q : ℤ × ℤ → ℤ)
    (hinj : ∀ i j, p i = p j → q i = q j → i = j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ i ∈ u, ∀ j ∈ u, (p i:ℝ) - p j ≤ a)
    (hq : ∀ i ∈ u, ∀ j ∈ u, p i = p j → (q i:ℝ) - q j ≤ b) :
    (u.card:ℝ) ≤ (1+a)*(1+b) := by
  have ht := count ha (u.image p) (by
    intro r hr t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact hp i hi j hj)
  let v (n : ℤ) := u.filter (fun i => p i = n)
  have hc : u.card = ∑ n ∈ u.image p, (v n).card :=
    Finset.card_eq_sum_card_fiberwise (f := p) (fun _ h => Finset.mem_image_of_mem p h)
  rw [hc,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1+b))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n _
  have hinj' : InjOn q ↑(v n) := by
    intro i hi j hj he
    exact hinj i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) he
  rw [← Finset.card_image_of_injOn hinj']
  apply count hb
  intro r hr t ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  exact hq i hi j hj (hi'.trans hj'.symm)

theorem width (w : Window S) (hx : x ∈ S) (hy : y ∈ S) :
    |x-y| ≤ volume.real S := by
  obtain ⟨a,b,hab,rfl⟩ := w.as_interval
  rw [volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)]
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

theorem variation (w : Window S) (hf : Graph s S f) (hx : x ∈ S) (hy : y ∈ S) :
    |f x-f y| ≤ s*|x-y| := by
  suffices aux : ∀ a ∈ S, ∀ b ∈ S, a < b → |f b-f a| ≤ s*|b-a| by
    rcases lt_trichotomy x y with h|h|h
    · rw [abs_sub_comm,abs_sub_comm x]
      exact aux _ hx _ hy h
    · simp [h]
    exact aux _ hy _ hx h
  intro a ha b hb hab
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    (hf.cont.mono (w.conn.out ha hb))
    (fun x hx => (hf.diff x (w.conn.out ha hb (Ioo_subset_Icc_self hx))).hasDerivAt)
  have hh := hf.slope _ (w.conn.out ha hb (Ioo_subset_Icc_self hc))
  rw [he,abs_div] at hh
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))).mp hh

/-- A lifted band is an ordinary open strip above the graph, before periodization. -/
def band (S : Set ℝ) (f : ℝ → ℝ) (ε : ℝ) :=
  {p : Point | p.2 ∈ S ∧ p.1-f p.2 ∈ Ioo 0 ε}

def move (i : ℤ × ℤ) (p : Point) : Point := (p.1+i.1,p.2+i.2)

def hit (S : Set ℝ) (f : ℝ → ℝ) (ε : ℝ) (h : ℝ → ℝ) (i : ℤ × ℤ) (x : ℝ) :=
  move i (x,h x) ∈ band S f ε

theorem differences (ws : Window S) (wt : Window T) (hf : Graph s S f) (hh : Graph s T h)
    {i j : ℤ × ℤ} (hx : x ∈ T) (hy : y ∈ T)
    (hi : hit S f ε h i x) (hj : hit S f ε h j y) :
    let u := (h x + i.2) - (h y + j.2)
    |x-y+(i.1-j.1:ℝ)| ≤ s*|u|+ε ∧ |u-(i.2-j.2:ℝ)| ≤ s*|x-y| := by
  change h x+i.2 ∈ S ∧ x+i.1 - f (h x+i.2) ∈ Ioo 0 ε at hi
  change h y+j.2 ∈ S ∧ y+j.1 - f (h y+j.2) ∈ Ioo 0 ε at hj
  intro u
  refine ⟨?_,?_⟩
  · have hd := abs_le.mp (variation ws hf hi.1 hj.1)
    unfold u
    exact abs_le.mpr ⟨by linarith only [hi.2.1,hj.2.2,hd.1],by linarith only [hi.2.2,hj.2.1,hd.2]⟩
  rw [show u-(i.2-j.2:ℝ) = h x - h y by unfold u; ring]
  exact variation wt hh hx hy

theorem cell_width (ws : Window S) (wt : Window T) (hf : Graph s S f) (hh : Graph s T h)
    (hs : 0 ≤ s) (hs' : s < 1) {i : ℤ × ℤ}
    (hx : x ∈ T) (hy : y ∈ T) (hi : hit S f ε h i x) (hj : hit S f ε h i y) :
    |x-y| ≤ ε/(1-s*s) := by
  obtain ⟨h₁,h₂⟩ := differences ws wt hf hh hx hy hi hj
  rw [sub_self,add_zero] at h₁
  rw [sub_self,sub_zero] at h₂
  apply (le_div_iff₀ (by nlinarith only [hs,hs'] : 0 < 1-s*s)).mpr
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hs]

private theorem offsets {s t a b ε u v : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : 0 ≤ ε) (hu : |u| ≤ a) (hv : |v| ≤ b)
    (hg : |u+t| ≤ s*|v|+ε) (hh : |v-w| ≤ s*|u|) :
    t ≤ a+s*b+ε ∧ w ≤ b+s*a+ε ∧
      (t = 0 → w ≤ b+s*s*b+ε) ∧ (w = 0 → t ≤ a+s*s*a+ε) := by
  have ha : t ≤ a+s*|v|+ε := by linarith only [(abs_le.mp hu).1,(abs_le.mp hg).2]
  have hb : w ≤ b+s*|u| := by linarith only [(abs_le.mp hv).2,(abs_le.mp hh).1]
  refine ⟨by linarith only [ha,mul_le_mul_of_nonneg_left hv hs],
    by linarith only [hb,mul_le_mul_of_nonneg_left hu hs,he],?_,?_⟩
  · intro ht
    rw [ht,add_zero] at hg
    have h₁ := hg.trans (add_le_add (mul_le_mul_of_nonneg_left hv hs) le_rfl)
    linarith only [hb,mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_right hs' he]
  intro hp
  rw [hp,sub_zero] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left hu hs)
  linarith only [ha,mul_le_mul_of_nonneg_left h₁ hs]

def overlap (s ε : ℝ) := (1+s+ε)*(1+s*s+ε)

private theorem products (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) (hs : 0 ≤ s) (he : 0 ≤ ε) :
    (1+(a+s*b+ε))*(1+(b+s*s*b+ε)) ≤ overlap s ε * ((1+a)*(1+b)) := by
  rw [overlap,mul_mul_mul_comm]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · linarith only [hs,mul_le_mul_of_nonneg_left hab hs,mul_nonneg he ha]
  linarith only [mul_self_nonneg s,mul_nonneg he hb]

theorem meeting_count (ws : Window S) (wt : Window T) (hf : Graph s S f) (hh : Graph s T h)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (he : 0 ≤ ε) (v : Finset (ℤ × ℤ))
    (hv : ∀ i ∈ v, ∃ x ∈ T, hit S f ε h i x) :
    (v.card:ℝ) ≤ overlap s ε * ((1+volume.real S)*(1+volume.real T)) := by
  have hc (i : ℤ × ℤ) (hi : i ∈ v) (j : ℤ × ℤ) (hj : j ∈ v) :
      (i.1-j.1:ℝ) ≤ volume.real T+s*volume.real S+ε ∧
      (i.2-j.2:ℝ) ≤ volume.real S+s*volume.real T+ε ∧
      ((i.1-j.1:ℝ) = 0 → (i.2-j.2:ℝ) ≤ volume.real S+s*s*volume.real S+ε) ∧
      ((i.2-j.2:ℝ) = 0 → (i.1-j.1:ℝ) ≤ volume.real T+s*s*volume.real T+ε) := by
    obtain ⟨x,hx,hix⟩ := hv i hi
    obtain ⟨y,hy,hjy⟩ := hv j hj
    have hd := differences ws wt hf hh hx hy hix hjy
    exact offsets hs hs' he (width wt hx hy) (width ws hix.1 hjy.1) hd.1 hd.2
  have ha : 0 ≤ volume.real T := measureReal_nonneg
  have hb : 0 ≤ volume.real S := measureReal_nonneg
  rcases le_total (volume.real S) (volume.real T) with h|h
  · rw [mul_comm (1+volume.real S)]
    apply le_trans _ (products ha hb h hs he)
    exact pairs v Prod.fst Prod.snd (fun i j h₁ h₂ => Prod.ext h₁ h₂)
      (by positivity) (by positivity) (fun i hi j hj => (hc _ hi _ hj).1)
      (fun i hi j hj heq => (hc _ hi _ hj).2.2.1 (sub_eq_zero.mpr (congrArg Int.cast heq)))
  apply le_trans _ (products hb ha h hs he)
  exact pairs v Prod.snd Prod.fst (fun i j h₁ h₂ => Prod.ext h₂ h₁)
    (by positivity) (by positivity) (fun i hi j hj => (hc _ hi _ hj).2.1)
    (fun i hi j hj heq => (hc _ hi _ hj).2.2.2 (sub_eq_zero.mpr (congrArg Int.cast heq)))

end StandardMapModerateThreshold.Seam

/-!
## Periodizing a finite-width strip in the plane
-/

namespace StandardMapModerateThreshold.Seam

open Real Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal Pointwise

variable {x y z s a b B g w p ε : ℝ} {S T : Set ℝ} {f h : ℝ → ℝ}

def tile (U : Set Point) (i : ℤ × ℤ) (p : Point) : ℝ :=
  U.indicator (fun _ => 1) (move i p)

def cover (U : Set Point) (p : Point) := ∑' i, tile U i p

variable {U W : Set Point}

theorem cover_cyclic (U : Set Point) : Cyclic (cover U) := by
  intro x y n m
  have he (i : ℤ × ℤ) : tile U i (x+n,y+m) = tile U ((n,m)+i) (x,y) := by
    simp only [tile,move,Prod.fst_add,Prod.snd_add,Int.cast_add,add_assoc]
  unfold cover
  simp_rw [he]
  exact (Equiv.addLeft (n,m)).tsum_eq (fun i => tile U i (x,y))

theorem move_extent (hu : Bornology.IsBounded U) (hw : Bornology.IsBounded W) :
    ∃ e : Finset ℤ, ∀ p ∈ W, ∀ i : ℤ × ℤ, move i p ∈ U → i ∈ e ×ˢ e := by
  obtain ⟨a,ha⟩ := (hu.sub hw).image_fst.exists_norm_le
  obtain ⟨b,hb⟩ := (hu.sub hw).image_snd.exists_norm_le
  let c := max a b
  let n := ⌈c⌉
  have he {i : ℤ} (hi : ‖(i:ℝ)‖ ≤ c) : i ∈ Finset.Icc (-n) n := by
    rw [Real.norm_eq_abs] at hi
    have hz := abs_le.mp (hi.trans (Int.le_ceil c))
    rw [Finset.mem_Icc]
    exact_mod_cast hz
  refine ⟨Finset.Icc (-n) n,fun p hp i hi => ?_⟩
  have hj : ((i.1:ℝ),(i.2:ℝ)) ∈ U-W := ⟨_,hi,_,hp,by ext <;> simp [move]⟩
  exact Finset.mem_product.mpr ⟨he ((ha _ (mem_image_of_mem Prod.fst hj)).trans (le_max_left _ _)),
    he ((hb _ (mem_image_of_mem Prod.snd hj)).trans (le_max_right _ _))⟩

theorem tile_out {i : ℤ × ℤ} {u : Point} (hi : move i u ∉ U) : tile U i u = 0 :=
  indicator_of_notMem hi _

theorem tile_in {i : ℤ × ℤ} {u : Point} (hi : move i u ∈ U) : tile U i u = 1 :=
  indicator_of_mem hi _

theorem tile_pay (hu : MeasurableSet U) (i : ℤ × ℤ) : Pay (tile U i) :=
  ((pay_const (X := Point) zero_le_one).ind hu).comp (by unfold move; fun_prop)

theorem cover_pay (hu : MeasurableSet U) (hb : Bornology.IsBounded U) : Pay (cover U) := by
  refine ⟨Measurable.tsum (fun i => (tile_pay hu i).meas),
    fun u => tsum_nonneg (fun i => (tile_pay hu i).nn u),?_⟩
  obtain ⟨e,he⟩ := move_extent hb ((isCompact_Icc (a := (0:ℝ)) (b := 1)).isBounded.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)).isBounded)
  refine ⟨(e ×ˢ e).card,by positivity,?_⟩
  rintro ⟨x,y⟩
  let u : Point := (Int.fract x,Int.fract y)
  have hm (x : ℝ) : Int.fract x ∈ Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have hw := he u ⟨hm x,hm y⟩
  have hf : cover U (x,y) = cover U u := by
    simpa [u] using (cover_cyclic U (Int.fract x) (Int.fract y) ⌊x⌋ ⌊y⌋)
  rw [hf,cover,tsum_eq_sum (s := e ×ˢ e) (fun i hi => tile_out (fun hu => hi (hw i hu)))]
  apply le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
  intro i _
  by_cases h : move i u ∈ U
  · exact (tile_in h).le
  rw [tile_out h]
  norm_num

theorem band_meas (w : Window S) (hf : Graph s S f) (ε : ℝ) :
    MeasurableSet (band S f ε) := by
  classical
  let H := S.piecewise f (fun _ => 0)
  have hh : Measurable H := hf.cont.measurable_piecewise continuousOn_const w.op.measurableSet
  have he : band S f ε = (Prod.snd ⁻¹' S) ∩ (fun p : Point => p.1 - H p.2) ⁻¹' Ioo 0 ε := by
    ext p
    by_cases hp : p.2 ∈ S <;> simp [band,H,hp]
  rw [he]
  exact (measurable_snd w.op.measurableSet).inter
    ((measurable_fst.sub (hh.comp measurable_snd)) measurableSet_Ioo)

theorem band_bounded (w : Window S) (hf : Graph s S f) (ε : ℝ) :
    Bornology.IsBounded (band S f ε) := by
  apply ((hf.bdd.add (window_Ioo 0 ε).bdd).prod w.bdd).subset
  intro p hp
  exact ⟨⟨_,mem_image_of_mem _ hp.1,_,hp.2,add_sub_cancel _ _⟩,hp.1⟩

theorem cover_band_pay (w : Window S) (hf : Graph s S f) (ε : ℝ) :
    Pay (cover (band S f ε)) := cover_pay (band_meas w hf ε) (band_bounded w hf ε)

theorem small_set {U : Set ℝ} (hb : 0 ≤ B) (h : ∀ x ∈ U, ∀ y ∈ U, x-y ≤ B) :
    volume.real U ≤ B := by
  rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
  · simpa [he] using hb
  have ha : BddBelow U := ⟨z-B,fun x hx => by linarith only [h z hz x hx]⟩
  have hu : U ⊆ Icc (sInf U) (sInf U+B) := by
    intro x hx
    refine ⟨csInf_le ha hx,sub_le_iff_le_add.mp ?_⟩
    exact le_csInf ⟨z,hz⟩ fun y hy => by linarith only [h x hx y hy]
  apply (measureReal_mono hu measure_Icc_lt_top.ne).trans
  rw [volume_real_Icc,add_sub_cancel_left,max_eq_left hb]

theorem tile_price (ws : Window S) (wt : Window T) (hf : Graph s S f) (hh : Graph s T h)
    (hs : 0 ≤ s) (hs' : s < 1) (he : 0 ≤ ε) (i : ℤ × ℤ) :
    (∫ x in T, tile (band S f ε) i (x,h x)) ≤ ε/(1-s*s) := by
  let U := T ∩ {x | hit S f ε h i x}
  have hu : MeasurableSet U := by
    classical
    let g := T.piecewise h (fun _ => 0)
    have hg : Measurable g := hh.cont.measurable_piecewise continuousOn_const wt.op.measurableSet
    have heq : U = T ∩ (fun x : ℝ => move i (x,g x)) ⁻¹' band S f ε := by
      ext x
      by_cases hx : x ∈ T <;> simp [U,hit,g,hx]
    rw [heq]
    exact wt.op.measurableSet.inter ((show Measurable (fun x : ℝ => move i (x,g x))
      by unfold move; fun_prop) (band_meas ws hf ε))
  let c := fun _ : ℝ => (1:ℝ)
  have heq : (∫ x in T, tile (band S f ε) i (x,h x)) = ∫ x, U.indicator c x := by
    rw [← integral_indicator wt.op.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      by_cases hm : move i (x,h x) ∈ band S f ε
      · rw [tile_in hm,indicator_of_mem (show x ∈ U from ⟨hx,hm⟩)]
      rw [tile_out hm,indicator_of_notMem (show x ∉ U from fun hu => hm hu.2)]
    rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ U from fun hu => hx hu.1)]
  rw [heq,integral_indicator hu,setIntegral_const,smul_eq_mul,mul_one]
  have hn : 0 < 1-s*s := by nlinarith only [hs,hs']
  exact small_set (div_nonneg he hn.le) (fun x hx y hy =>
    (le_abs_self _).trans (cell_width ws wt hf hh hs hs' hx.1 hy.1 hx.2 hy.2))

def angle (s ε : ℝ) := overlap s ε / (1-s*s)

theorem cover_bound (ws : Window S) (hf : Graph s S f)
    (hs : 0 ≤ s) (hs' : s < 1) (he : 0 ≤ ε) :
    Bound s (cover (band S f ε)) (ε*angle s ε*(1+volume.real S))
      (ε*angle s ε*(1+volume.real S)) := by
  classical
  intro T wt h hh
  obtain ⟨e,he'⟩ := move_extent (band_bounded ws hf ε) (wt.bdd.prod hh.bdd)
  let v := (e ×ˢ e).filter (fun i => ∃ x ∈ T, hit S f ε h i x)
  have hv (i : ℤ × ℤ) (hi : i ∈ v) := (Finset.mem_filter.mp hi).2
  have eq : (∫ x in T, cover (band S f ε) (x,h x)) =
      ∫ x in T, ∑ i ∈ v, tile (band S f ε) i (x,h x) := by
    apply setIntegral_congr_fun wt.op.measurableSet
    intro x hx
    apply tsum_eq_sum
    intro i hi
    exact tile_out (fun hm => hi (Finset.mem_filter.mpr
      ⟨he' (x,h x) ⟨hx,mem_image_of_mem h hx⟩ i hm,x,hx,hm⟩))
  have hi (i : ℤ × ℤ) (_ : i ∈ v) := graph_int wt hh (tile_pay (band_meas ws hf ε) i)
  rw [eq,integral_finsetSum v hi]
  apply (Finset.sum_le_sum (s := v) (fun i _ => tile_price ws wt hf hh hs hs' he i)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hn : 0 < 1-s*s := by nlinarith only [hs,hs']
  apply (mul_le_mul_of_nonneg_right (meeting_count ws wt hf hh hs hs'.le he v hv)
    (div_nonneg he hn.le)).trans_eq
  unfold angle
  ring

end StandardMapModerateThreshold.Seam

/-!
## Unfolding the integral of a periodic weight on a strip
-/

namespace StandardMapModerateThreshold.Seam

open Real Flow Large MeasureTheory Set Filter OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x y z s a b p ε : ℝ} {S : Set ℝ} {f h : ℝ → ℝ} {F G : Point → ℝ}

local notation "I" => Ioo (0:ℝ) 1

theorem unfold_axis {e : Finset ℤ} (hf : Integrable f)
    (he : ∀ x ∈ I, ∀ i ∉ e, f (x+i) = 0) :
    (∫ x, f x) = ∫ x in I, ∑ i ∈ e, f (x+i) := by
  have hi (i : ℤ) (_ : i ∈ e) : IntegrableOn (fun x => f (x+i)) I :=
    (hf.comp_add_right i).integrableOn
  rw [integral_finsetSum e hi,← hf.hasSum_intervalIntegral_comp_add_int.tsum_eq]
  simp_rw [← oo_eq (zero_le_one : (0:ℝ) ≤ 1)]
  refine tsum_eq_sum (s := e) (fun i hi => ?_)
  exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => he x hx _ hi)

def sumIn (F : Point → ℝ) (U : Set Point) (y : ℝ) :=
  ∫ x, U.indicator F (x,y)

variable {U : Set Point}

theorem support_sum (hb : Bornology.IsBounded U) (hm : MeasurableSet U) (hF : Pay F) :
    Integrable (sumIn F U) := by
  have h : (volume.prod (volume : Measure ℝ)) U ≠ ∞ := hb.measure_lt_top.ne
  exact ((hF.int_on h).integrable_indicator hm).integral_prod_right

theorem section_int (hb : Bornology.IsBounded U) (hm : MeasurableSet U) (hF : Pay F) (y : ℝ) :
    Integrable (fun x => U.indicator F (x,y)) := by
  let V := (fun x => (x,y)) ⁻¹' U
  have hv : Bornology.IsBounded V := hb.image_fst.subset fun x hx => ⟨(x,y),hx,rfl⟩
  have hp : Pay (fun x => F (x,y)) := hF.comp (by fun_prop)
  exact (hp.int_on hv.measure_lt_top.ne).integrable_indicator (hm.preimage (by fun_prop))

theorem cover_integral (hb : Bornology.IsBounded U) (hm : MeasurableSet U)
    (hF : Pay F) (hp : Cyclic F) :
    (∫ y, sumIn F U y) = ∫ y in I, ∫ x in I, cover U (x,y)*F (x,y) := by
  obtain ⟨e,he⟩ := move_extent hb ((window_Ioo 0 1).bdd.prod (window_Ioo 0 1).bdd)
  obtain ⟨e',he'⟩ := move_extent hb
    (hb.image_fst.prod (window_Ioo 0 1).bdd)
  let E := e ∪ e'
  have h₁ (y : ℝ) (hy : y ∈ I) (i : ℤ) (hi : i ∉ E) : sumIn F U (y+i) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    apply indicator_of_notMem
    intro hx
    have he'' := he' (x,y) ⟨⟨_,hx,rfl⟩,hy⟩ (0,i) (by simpa [move] using hx)
    exact hi (Finset.mem_union_right _ (Finset.mem_product.mp he'').2)
  have h₂ (y : ℝ) (hy : y ∈ I) (i : ℤ) :
      sumIn F U (y+i) = ∫ x in I, ∑ j ∈ E, U.indicator F (x+j,y+i) := by
    apply unfold_axis (section_int hb hm hF _)
    intro x hx j hj
    exact indicator_of_notMem (fun h => hj (Finset.mem_union_left _
      (Finset.mem_product.mp (he (x,y) ⟨hx,hy⟩ (j,i) h)).1)) _
  rw [unfold_axis (support_sum hb hm hF) h₁]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have h₃ (i : ℤ) (_ : i ∈ E) :
      IntegrableOn (fun x => ∑ j ∈ E, U.indicator F (x+j,y+i)) I := by
    apply integrable_finsetSum
    intro j _
    exact ((section_int hb hm hF (y+i)).comp_add_right j).integrableOn
  simp_rw [h₂ _ hy]
  rw [← integral_finsetSum E h₃]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hz : ∀ i ∉ E ×ˢ E, tile U i (x,y) = 0 := by
    intro i hi
    apply tile_out
    intro hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (he (x,y) ⟨hx,hy⟩ i hu)
    exact hi (Finset.mem_product.mpr ⟨Finset.mem_union_left _ h₁,Finset.mem_union_left _ h₂⟩)
  dsimp only
  rw [cover,tsum_eq_sum hz,Finset.sum_product,Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hu : move (j,i) (x,y) ∈ U
  · rw [tile_in hu,indicator_of_mem (show (x+j,y+i) ∈ U from hu),one_mul,hp]
  rw [tile_out hu,indicator_of_notMem (show (x+j,y+i) ∉ U from hu),zero_mul]

def smear (F : Point → ℝ) (ε : ℝ) (p : Point) :=
  (∫ u in Ioo 0 ε, F (p.2+u,p.1))/ε

theorem smear_periodic (hp : Cyclic F) (ε : ℝ) : Cyclic (smear F ε) := by
  intro x y m n
  simp only [smear,add_right_comm y (↑n),hp _ _ n m]

theorem smear_le (hF : Pay F) (hb : ∀ p, F p ≤ b) (he : 0 < ε) (p : Point) :
    smear F ε p ≤ b := by
  apply (div_le_iff₀ he).mpr
  have hi : IntegrableOn (fun u => F (p.2+u,p.1)) (Ioo 0 ε) := hF.int (by fun_prop)
  apply (setIntegral_mono_on hi (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
    (fun u _ => hb _)).trans_eq
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,sub_zero,max_eq_left he.le,mul_comm]

theorem smear_pay (hF : Pay F) (he : 0 < ε) : Pay (smear F ε) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 ε)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : Measurable (fun p : Point × ℝ => F (p.1.2+p.2,p.1.1)) :=
    hF.meas.comp (by fun_prop)
  obtain ⟨b,hb,hb'⟩ := hF.bd
  exact ⟨hm.stronglyMeasurable.integral_prod_right'.measurable.div_const _,
    fun p => div_nonneg (integral_nonneg (fun _ => hF.nn _)) he.le,b,hb,smear_le hF hb' he⟩

theorem smear_strip (hw : Window S) (he : 0 < ε) :
    (∫ y in S, smear F ε (y,f y)) = (∫ y, sumIn F (band S f ε) y)/ε := by
  have heq (y : ℝ) : sumIn F (band S f ε) y =
      S.indicator (fun y => ∫ u in Ioo 0 ε, F (f y + u,y)) y := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy,sumIn]
      have hi (x : ℝ) : (band S f ε).indicator F (x,y) =
          (Ioo (f y) (f y + ε)).indicator (fun x => F (x,y)) x := by
        have hu : (x,y) ∈ band S f ε ↔ x ∈ Ioo (f y) (f y+ε) := by
          simp only [band,mem_ofPred_eq,hy,true_and,mem_Ioo]
          constructor
          · rintro ⟨ha,hb⟩; constructor <;> linarith only [ha,hb]
          rintro ⟨ha,hb⟩; constructor <;> linarith only [ha,hb]
        simp only [indicator,hu]
      simp_rw [hi]
      rw [integral_indicator measurableSet_Ioo,oo_eq (by linarith only [he]),oo_eq he.le,
        intervalIntegral.integral_comp_add_left (fun x => F (x,y)) (f y),add_zero]
    rw [indicator_of_notMem hy,sumIn]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x => indicator_of_notMem
      (show (x,y) ∉ band S f ε from fun h => hy h.1) _)
  simp_rw [heq]
  rw [integral_indicator hw.op.measurableSet,← integral_div]
  rfl

def pair (F G : Point → ℝ) :=
  ∫ z, F (lift z) * G (lift z) ∂OAI.StandardMapEntropy.area

structure Bundle (s a : ℝ) (F : Point → ℝ) : Prop where
  pay : Pay F
  period : Cyclic F
  positive : 0 ≤ a
  cap : ∀ {G : Point → ℝ} {C : ℝ}, Pay G → Cyclic G → 0 ≤ C → Bound s G C C →
    pair F G ≤ a*C

theorem angle_pos (hs : 0 ≤ s) (hs' : s < 1) (he : 0 ≤ ε) : 0 < angle s ε := by
  have hh : 0 < 1-s*s := by nlinarith only [hs,hs']
  unfold angle overlap
  positivity

theorem Bundle.bound (h : Bundle s a F) (hs : 0 ≤ s) (hs' : s < 1) (he : 0 < ε) :
    Bound s (smear F ε) (a*angle s ε) (a*angle s ε) := by
  intro S hw f hf
  have hv := cover_band_pay hw hf ε
  have hc := cover_cyclic (band S f ε)
  have hd := angle_pos hs hs' he.le
  have hb := h.cap hv hc (by positivity) (cover_bound hw hf hs hs' he.le)
  have hp : Cyclic (fun u => cover (band S f ε) u*F u) := by
    intro x y i j
    dsimp only
    rw [h.period,hc x y i j]
  have hi := transfer_integral (hv.mul h.pay) hp
  have hj : pair F (cover (band S f ε)) = ∫ y, sumIn F (band S f ε) y := by
    rw [cover_integral (band_bounded hw hf ε) (band_meas hw hf ε) h.pay h.period,← hi]
    unfold pair
    simp_rw [mul_comm (F _)]
  rw [hj] at hb
  rw [smear_strip hw he,div_le_iff₀ he]
  exact hb.trans_eq (by ring)

theorem small_meeting (h : Bundle s a F) (j : Bundle s b G)
    (hs : 0 ≤ s) (hs' : s < 1) (he : 0 < ε) :
    pair F (smear G ε) ≤ a*(b*angle s ε) :=
  h.cap (smear_pay j.pay he) (smear_periodic j.period ε)
    (mul_nonneg j.positive (angle_pos hs hs' he.le).le) (j.bound hs hs' he)

end StandardMapModerateThreshold.Seam
