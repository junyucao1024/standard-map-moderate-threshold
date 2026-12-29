module

public import StandardMapModerateThreshold.Balance.Local

/-!
# Marginal length estimates from the suffix tests
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q : ℤ → ℝ}
variable {i j : ℕ} {a : ℤ}

theorem Regular.whole (h : Regular Λ d w y z p q) (hj : 3150 ≤ j)
    (ho : Out d w a true (rate true+0.0001) j) :
    (j:ℝ) ≤ 3.098*excess d a (a+j)+1.24*seg y a (a+j)+1.88*seg z a (a+j)+
      3150*seg p a (a+j)+26.54*seg q a (a+j) := by
  have hh := h.long_wide hj ho
  have ha : a ≤ a+cut j := by omega
  have hb : a+cut j ≤ a+j := by have := cut_lt (show 304 ≤ j by omega); omega
  have hv := (bill_bound h.rows hb).2
  have hc := h.upper hb
  have hl := h.lower hb
  have he := h.path.across ha
  push_cast at hl hc
  have ht := seg_mono h.ypos ha (le_refl (a+j))
  have hz := seg_mono h.zpos ha (le_refl (a+j))
  have hd : 0.324*(j:ℝ) ≤ excess d a (a+j) + 0.397*seg y a (a+j)
      + 0.604*seg z a (a+j) + 494 := by
    rw [excess,← seg_join _ ha hb]
    simp only [Out,rate,reserve,ite_true] at ho
    linarith only [ho,hc,hl,hv,he,ht,hz,min_le_left 431.12 (max 0 (0.23*((j:ℝ)-220))),
      cut_bound j,Nat.cast_nonneg (α:=ℝ) j,seg_nn h.ypos a (a+j),seg_nn h.zpos a (a+j),
      Nat.cast_nonneg (α:=ℝ) (cut j)]
  linarith only [hd,hh,h.path.loss.pos a (a+j) (by omega),seg_nn h.ypos a (a+j),
    seg_nn h.zpos a (a+j),seg_nn h.ppos a (a+j),seg_nn h.qpos a (a+j)]

theorem Regular.sum (h : Regular Λ d w y z p q) (hj : 2350 ≤ j)
    (ho : Out d w a false (rate false+0.0001) j) :
    0.398*seg (steps d) a (a+j) ≤ excess d a (a+j) + 0.53*seg y a (a+j) + 55 := by
  have hl := h.lower (show a ≤ a+j by omega)
  rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at hl
  have he := ho.head h.rows h.path (by omega)
  rw [bill,mix_sum,Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at he
  have hp := seg_nn h.ypos a (a+j)
  have hn := seg_nn h.path.unit.floor a (a+j)
  have ht := h.rows.upper (show a ≤ a+j by omega)
  rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at ht
  rw [excess]
  rcases max_choice (0.999*seg (steps d) a (a+j) + 0.001*seg w a (a+j)) (0.756*(j:ℝ)) with ha|ha <;> rw [ha] at he <;>
    linarith only [hl,he,ht,hp,hn,cut_bound j,show (2350:ℝ) ≤ j by exact_mod_cast hj]

def row (d : ℤ → ℤ → ℝ) (x : ℝ) (i : ℤ) := (1-x)+x*steps d i

def gain (x : ℝ) := (1-x)*2.315+x*2.014

theorem gain_pos (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ gain x := by
  unfold gain; linarith only [hx.1,hx.2]

theorem row_range (hd : Path Λ d) (hx : x ∈ Icc (0:ℝ) 1) (a : ℤ) :
    steps d a ≤ row d x a ∧ row d x a ≤ 1 := by
  unfold row
  have hu := hd.unit.ceiling a
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hu)]
  linarith only [mul_nonneg hx.1 (sub_nonneg.mpr hu)]

end StandardMapModerateThreshold.Balance

/-!
## The unmarked portion of each selected witness
-/

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q f : ℤ → ℝ}
variable {i j : ℕ} {a b t s r N : ℤ}

def gainAt (d : ℤ → ℤ → ℝ) (i : ℤ) := incoming d 0 (i+1)

def forecast (Λ : ℝ) (d : ℤ → ℤ → ℝ) (i : ℤ) :=
  localMean d (i+1) 1460 1460 + err Λ 1460 +
    if i < 2920 then gainAt d i else 0

theorem gainAt_nn (hd : Path Λ d) (i : ℤ) : 0 ≤ gainAt d i := hd.incoming_nonneg _ _

theorem gainAt_le (hd : Path Λ d) (i : ℤ) : gainAt d i ≤ 2*steps d i := by
  rw [gainAt,incoming,add_sub_cancel_right,steps]
  linarith only [hd.tri 0 (i+1) i,hd.symm (i+1) i]

theorem forecast_nn (hd : Path Λ d) (i : ℤ) : 0 ≤ forecast Λ d i := by
  have he : 0 ≤ err Λ 1460 := by have := hd.pos; unfold err; positivity
  exact add_nonneg (add_nonneg (hd.localMean_nonneg _ _ _) he)
    (ite_nonneg (gainAt_nn hd i) le_rfl)

theorem forecast_pay (hd : Path Λ d) (h : ¬ Mark Λ d a) :
    gainAt d a ≤ forecast Λ d a := by
  by_cases hr : a < 2920
  · rw [forecast,ite_eq_left hr]
    have he : 0 ≤ err Λ 1460 := by have := hd.pos; unfold err; positivity
    exact le_add_of_nonneg_left (add_nonneg (hd.localMean_nonneg _ _ _) he)
  have hc : Clear d Λ (a+1) 1460 (a+1).toNat := by
    by_contra hh
    exact h ⟨by omega,hh⟩
  have hl : 1460 ≤ (a+1).toNat := by omega
  have hx := hd.average (by decide : 0 < 1460) (by decide : 0 < 1460) hl
    (by rw [max_eq_right (by omega : 1460+1460-1 ≤ (a+1).toNat)]; exact hc)
  rw [recent,show a+1-↑(a+1).toNat = 0 by omega] at hx
  rwa [forecast,ite_eq_right hr,add_zero]

theorem gainAt_total (hd : Path Λ d) (hb : a ≤ b) :
    excess d a b ≤ seg (gainAt d) a b := by
  unfold gainAt
  rw [incoming_sum d 0 hb,excess]
  linarith only [hd.tri 0 a b]

def rebate (Λ : ℝ) (d : ℤ → ℤ → ℝ) (y : ℤ → ℝ) (i : ℤ) :=
  steps d i + y i + 0.5*(forecast Λ d i - gainAt d i)

theorem Regular.rebate_nn (h : Regular Λ d w y z p q) (i : ℤ) : 0 ≤ rebate Λ d y i := by
  unfold rebate
  linarith only [gainAt_le h.path i,h.ypos i,forecast_nn h.path i]

theorem Regular.run (h : Regular Λ d w y z p q) (hx : x ∈ Icc (0:ℝ) 1)
    (hi : ∀ i, f i ≤ row d x i) (hm : ∀ i, 0 < f i → ¬ Recent Λ d i)
    (_hab : a ≤ b) (hbr : b ≤ r) (hbefore : b = a ∨ Mark Λ d (b-1))
    (hc : ∀ i, b ≤ i → i < r → ¬ Mark Λ d i) :
    seg f b r ≤ ((1-x)*100/87+x)*seg (rebate Λ d y) b r + if b = a then (1-x)*100/87*60 else 0 := by
  have hx' := sub_nonneg.mpr hx.2
  have hD : 0 ≤ (1-x)*100/87+x := add_nonneg (by positivity) hx.1
  have hr := mul_nonneg hD (seg_nn h.rebate_nn b r)
  have hs : seg (steps d) b r + seg y b r ≤ seg (rebate Λ d y) b r := by
    rw [← seg_add]
    apply seg_le
    intro i hb hi'
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (forecast_pay h.path (hc i hb hi'))))
  have hrows (t : ℤ) (ht : b ≤ t) (ht' : t ≤ r) :
      seg f t r ≤ ((r:ℝ)-t)*(1-x)+x*seg (steps d) b r := by
    have h₁ : seg f t r ≤ seg (row d x) t r := seg_le fun i _ _ => hi i
    unfold row at h₁
    rw [seg_add,seg_mul,seg_const _ ht'] at h₁
    exact h₁.trans (by gcongr; exact hx.1; exact seg_mono h.path.unit.floor ht le_rfl)
  have h₁ := mul_le_mul_of_nonneg_left (h.lower hbr) hx'
  have h₂ := mul_le_mul_of_nonneg_left hs hD
  have h₃ := mul_nonneg hx.1 (seg_nn h.ypos b r)
  by_cases he : b = a
  · rw [ite_eq_left he]
    linarith only [hrows b le_rfl hbr,h₁,h₂,h₃]
  rw [ite_eq_right he]
  have ht (t : ℤ) (ht : b ≤ t) (ht' : t < b+80) : f t ≤ 0 :=
    le_of_not_gt fun hf => hm _ hf ⟨b-1,by omega,by omega,hbefore.resolve_left he⟩
  rcases le_total r (b+80) with ht'|ht'
  · exact (Finset.sum_nonpos (s:=Finset.Ico b r) fun i hi' => ht i
      (Finset.mem_Ico.mp hi').1 ((Finset.mem_Ico.mp hi').2.trans_le ht')).trans (by simpa using hr)
  have hh : seg f b (b+80) ≤ 0 := Finset.sum_nonpos fun _ h' =>
    ht _ (Finset.mem_Ico.mp h').1 (Finset.mem_Ico.mp h').2
  rw [← seg_join f (show b ≤ b+80 by omega) ht']
  have h₄ := hrows (b+80) (by omega) ht'
  push_cast at h₄
  linarith only [hh,h₄,h₁,h₂,h₃,hx']

theorem Regular.cluster (h : Regular Λ d w y z p q) (hx : x ∈ Icc (0:ℝ) 1)
    (hi : ∀ i, f i ≤ row d x i) (hm : ∀ i, 0 < f i → ¬ Recent Λ d i)
    (hab : a ≤ b) :
    seg f a b ≤ ((1-x)*100/87+x)*seg (rebate Λ d y) a b + (1-x)*100/87*60 := by
  classical
  let P (t : ℤ) := t ≤ b → (t = a ∨ Mark Λ d (t-1)) →
    seg f t b ≤ ((1-x)*100/87+x)*seg (rebate Λ d y) t b + if t = a then (1-x)*100/87*60 else 0
  suffices P a by simpa using this hab (Or.inl rfl)
  apply induct_up_to b
  · intro i hi' hib hh
    exact h.run hx hi hm (hab.trans hi') hib hh (by intros; omega)
  intro t hat htb ih _ hh
  let F := (Finset.Ico t b).filter (Mark Λ d)
  by_cases hF : F.Nonempty
  · let r := F.min' hF
    obtain ⟨htr,hM⟩ := Finset.mem_filter.mp (F.min'_mem hF)
    obtain ⟨ht,hr⟩ : t ≤ r ∧ r < b := Finset.mem_Ico.mp htr
    have hc (i : ℤ) (ht' : t ≤ i) (hr' : i < r) (hi' : Mark Λ d i) : False :=
      hr'.not_ge (F.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨ht',hr'.trans hr⟩,hi'⟩))
    have hs := h.run hx hi hm hat ht hh hc
    have hi' := ih (r+1) (by omega) (by omega) (Or.inr (by simpa using hM))
    rw [ite_eq_right (show r+1 ≠ a by omega)] at hi'
    have h₀ : f r ≤ 0 := le_of_not_gt fun hf => hm _ hf ⟨r,by omega,le_rfl,hM⟩
    have h₁ := mul_nonneg (add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (by norm_num : (0:ℝ) ≤ 100))
      (by norm_num : (0:ℝ) ≤ 87)) hx.1) (h.rebate_nn r)
    rw [← seg_join _ ht hr.le,← seg_join (rebate Λ d y) ht hr.le,seg_cons _ hr,
      seg_cons (rebate Λ d y) hr]
    linarith only [hs,hi',h₀,h₁]
  exact h.run hx hi hm hat htb.le hh fun i hit hib hmi =>
    hF ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hit,hib⟩,hmi⟩⟩

private theorem cost {S A Y P Q F T G J : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (hy : 0 ≤ Y) (hf : 0 ≤ F)
    (hl : 0.87*J-60-Y ≤ S) (he : 0.398*S ≤ A+0.53*Y+55)
    (hi : 1 ≤ P+Q/575+J/580000) (hg : A ≤ G)
    (ht : T ≤ ((1-x)*100/87+x)*(S+Y+0.5*(F-G)) + (1-x)*100/87*60) :
    T ≤ gain x*A+(2.8*Y+232*P+0.4*Q)+0.575*F := by
  let D := (1-x)*100/87+x
  have hd : 0 ≤ D := by unfold D; linarith only [hx.1,hx.2]
  have hu : D ≤ 1.15 := by unfold D; linarith only [hx.1]
  have h₁ : T ≤ D*(2.0126*A+(2.332*Y+139+0.5*F))+(1-x)*100/87*60 :=
    ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (by linarith only [hg,ha,hy,he] : S+Y+0.5*(F-G) ≤ _) hd) _)
  have h₂ : T ≤ D*(2.0126*A)+2.69*Y+229+0.575*F := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2.332*Y+139+0.5*F),
      hx.1,hy]
  have h₃ : 229 ≤ 232*P+0.4*Q+0.0013*A+0.002*Y :=
    by linarith only [hl,he,hi,ha,hy,hp]
  unfold gain
  unfold D at h₂
  linarith only [h₂,h₃,ha,hy,mul_nonneg (sub_nonneg.mpr hx.2) ha,mul_nonneg hx.1 ha]

theorem Regular.window (h : Regular Λ d w y z p q) (hx : x ∈ Icc (0:ℝ) 1)
    (hi : ∀ i, f i ≤ row d x i) (hm : ∀ i, 0 < f i → ¬ Recent Λ d i)
    (hj : 2350 ≤ j) (ho : Out d w a false (rate false+0.0001) j) :
    seg f a (a+j) ≤ gain x*excess d a (a+j)+
      (2.8*seg y a (a+j)+232*seg p a (a+j)+0.4*seg q a (a+j))+0.575*seg (forecast Λ d) a (a+j) := by
  have hb : a ≤ a+j := by omega
  have hh := h.cluster hx hi hm hb
  have hl := h.lower hb
  rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at hl
  unfold rebate at hh
  rw [seg_add,seg_add,seg_mul,seg_sub] at hh
  exact cost hx (h.path.loss.pos _ _ hb) (seg_nn h.ppos _ _) (seg_nn h.ypos _ _) (seg_nn (forecast_nn h.path) _ _) hl (h.sum hj ho) (h.long hj ho)
    (gainAt_total h.path hb) hh

theorem Regular.free (h : Regular Λ d w y z p q) (hx : x ∈ Icc (0:ℝ) 1)
    (hi : ∀ i, f i ≤ row d x i)
    (hm : ∀ i, 0 < f i → ¬ Recent Λ d i ∧ Internal d w i N) (hn : 0 ≤ N) :
    seg f 0 N ≤ gain x*excess d 0 N+
      (2.8*seg y 0 N+232*seg p 0 N+0.4*seg q 0 N)+0.575*seg (forecast Λ d) 0 N := by
  let C := ((h.path.loss.mul (gain_pos hx)).add
    ((((Account.seg h.ypos).mul (by norm_num : (0:ℝ) ≤ 2.8)).add
      ((Account.seg h.ppos).mul (by norm_num : (0:ℝ) ≤ 232))).add
        ((Account.seg h.qpos).mul (by norm_num : (0:ℝ) ≤ 0.4)))).add
          ((Account.seg (forecast_nn h.path)).mul (by norm_num : (0:ℝ) ≤ 0.575))
  apply C.greedy hn
  intro i hi' hi''
  rcases le_or_gt (f i) 0 with he|he
  · refine ⟨i+1,by omega,by omega,?_⟩
    rw [min_eq_left (by omega : i+1 ≤ N),seg_one]
    exact he.trans (C.pos _ _ (by omega))
  obtain ⟨j,hj,hj',ho⟩ := (hm i he).2
  refine ⟨i+j,by omega,hj',?_⟩
  rw [min_eq_left hj']
  exact h.window hx hi (fun i hh => (hm i hh).1) hj ho

theorem short_gain (hd : Path Λ d) (hn : 2920 ≤ N) :
    seg (forecast Λ d) 0 N = seg (fun i => localMean d (i+1) 1460 1460) 0 N +
      (N:ℝ)*err Λ 1460 + excess d 0 2920 := by
  have he : seg (fun i => if i < 2920 then gainAt d i else 0) 0 N = excess d 0 2920 := by
    rw [← seg_join _ (by decide : (0:ℤ) ≤ 2920) hn]
    have hl : seg (fun i => if i < 2920 then gainAt d i else 0) 0 2920 =
        seg (gainAt d) 0 2920 :=
      Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_Ico.mp hi).2
    have hr : seg (fun i => if i < 2920 then gainAt d i else 0) 2920 N =
        seg (fun _ => 0) 2920 N :=
      Finset.sum_congr rfl fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)
    rw [hl,hr,seg_const _ hn,mul_zero,add_zero]
    exact hd.increments (by decide : (0:ℤ) ≤ 2920)
  unfold forecast
  rw [seg_add,seg_add,he,seg_const _ (by omega : (0:ℤ) ≤ N),Int.cast_zero,sub_zero]

end StandardMapModerateThreshold.Balance

/-!
## Greedy selection for the two marginal counts
-/

namespace StandardMapModerateThreshold.Balance

open Real MeasureTheory Set Filter Long OAI.StandardMapEntropy
open scoped Topology ENNReal

variable {x Λ : ℝ} {d : ℤ → ℤ → ℝ} {w y z p q g f u : ℤ → ℝ}
variable {i j : ℕ} {a b N : ℤ}

open scoped Classical

theorem Regular.brief_count (h : Regular Λ d w y z p q) (hn : 0 ≤ N)
    (hi : ∀ i, f i ≤ 1) (hg : ∀ i, 0 ≤ i → i < N → 0 < f i →
      Seen d w i false (N-i).toNat ∧ ¬ Internal d w i N) :
    seg f 0 N ≤ 9.74*seg q 0 (N+1024) + 2350*seg p 0 (N+1024) := by
  let C := ((Account.seg h.qpos).mul (by norm_num : (0:ℝ) ≤ 9.74)).add
    ((Account.seg h.ppos).mul (by norm_num : (0:ℝ) ≤ 2350))
  apply C.count (by omega : 0 ≤ N+1024) (by omega) (by norm_num : (0:ℝ) ≤ 1) hi
  intro i hl hu hf
  obtain ⟨⟨j,hj,hj',ho⟩,hm⟩ := hg i hl hu hf
  have hv : j ≤ 2350 := by
    by_contra! hz
    exact hm ⟨j,hz.le,by omega,ho⟩
  refine ⟨i+j,by omega,by omega,?_⟩
  rw [one_mul,Int.cast_add,Int.cast_natCast,add_sub_cancel_left]
  exact h.brief hj hv ho

theorem Regular.wide (h : Regular Λ d w y z p q) (hn : 0 ≤ N)
    (hi : ∀ i, f i ≤ 1) (hg : ∀ i, 0 ≤ i → i < N → 0 < f i →
      Seen d w i true (N-i).toNat) :
    seg f 0 N ≤ 3.098*excess d 0 N + (1.24*seg y 0 (N+1024)+1.88*seg z 0 (N+1024))+
      (3150*seg p 0 (N+1024)+26.54*seg q 0 (N+1024)) := by
  have he : Account (fun a b => excess d (min a N) (min b N)) :=
    ⟨fun _ _ hh => h.path.loss.pos _ _ (min_le_min_right _ hh),
      fun h₁ h₂ => h.path.loss.join (min_le_min_right _ h₁) (min_le_min_right _ h₂)⟩
  let C := ((he.mul (by norm_num : (0:ℝ) ≤ 3.098)).add
    (((Account.seg h.ypos).mul (by norm_num : (0:ℝ) ≤ 1.24)).add
      ((Account.seg h.zpos).mul (by norm_num : (0:ℝ) ≤ 1.88)))).add
    (((Account.seg h.ppos).mul (by norm_num : (0:ℝ) ≤ 3150)).add
      ((Account.seg h.qpos).mul (by norm_num : (0:ℝ) ≤ 26.54)))
  have ee : excess d 0 N = excess d (min 0 N) (min (N+1024) N) := by
    rw [min_eq_left hn,min_eq_right (by omega : N ≤ N+1024)]
  rw [ee]
  apply C.count (by omega : 0 ≤ N+1024) (by omega) (by norm_num : (0:ℝ) ≤ 1) hi
  intro i hl hu hf
  obtain ⟨j,hj,hj',ho⟩ := hg i hl hu hf
  refine ⟨i+j,by omega,by omega,?_⟩
  rw [one_mul,Int.cast_add,Int.cast_natCast,add_sub_cancel_left,min_eq_left hu.le]
  rcases le_total j 3150 with h₁|h₁
  · have hv := h.path.loss.pos i (min (i+j) N) (by omega)
    linarith only [h.brief_wide hj h₁ ho,hv,seg_nn h.ypos i (i+j),seg_nn h.zpos i (i+j)]
  rw [min_eq_left (by omega : i+j ≤ N)]
  linarith only [h.whole h₁ ho]

def overhead (p q y : ℤ → ℝ) (N : ℤ) :=
  2.8*seg y 0 N + 2582*seg p 0 (N+1024) + 10.14*seg q 0 (N+1024)

theorem Regular.tally (h : Regular Λ d w y z p q) (hp : Purse d w p q u)
    (hn : 0 ≤ N) (hx : x ∈ Icc (0:ℝ) 1)
    (hi : ∀ i, f i ≤ row d x i)
    (hs : ∀ i, 0 ≤ i → i < N → 0 < f i → Seen d w i false (N-i).toNat)
    (hg : ∀ i, 0 ≤ g i) (hl : ∀ i, i < 0 → g i = 0) (hr : ∀ i, N ≤ i → g i = 0)
    (hg' : ∀ i, 0 ≤ i → i < N → Dual d w p i N true → 1 ≤ g i) :
    seg f 0 N ≤ gain x * excess d 0 N + overhead p q y N + 0.575*seg (forecast Λ d) 0 N +
      (seg g 0 N + 12*seg q (-757) (N+557) + 72*seg p (-488) (N+289))/0.6146 := by
  let F (i : ℤ) := if Internal d w i N then 0 else f i
  let G (i : ℤ) := if Internal d w i N ∧ ¬ Recent Λ d i then f i else 0
  let J (i : ℤ) := if Recent Λ d i ∧ Internal d w i N then f i else 0
  have hf (i : ℤ) : f i ≤ 1 := (hi i).trans (row_range h.path hx i).2
  have he : f = fun i => (F i + G i) + J i := by
    ext i
    by_cases h : Internal d w i N <;> by_cases hh : Recent Λ d i <;> simp [F,G,J,h,hh]
  have hb := h.brief_count (f:=F) hn (by
    intro i; unfold F; split
    · exact zero_le_one
    exact hf i) (by
    intro i hi₁ hi₂ hfi
    unfold F at hfi
    split at hfi
    · exact (lt_irrefl _ hfi).elim
    exact ⟨hs _ hi₁ hi₂ hfi,by assumption⟩)
  have hu := h.free (f:=G) hx (by
    intro i
    unfold G; split
    · exact hi i
    exact (h.path.unit.floor i).trans (row_range h.path hx i).1) (by
    intro i hg
    unfold G at hg
    split at hg
    · exact And.symm (by assumption)
    exact (lt_irrefl _ hg).elim) hn
  have hj := marked_cost (u:=J) hp h.path (by
    intro i; unfold J; split
    · exact hf i
    exact zero_le_one) hg hl hr (by
    intro i _ _ hj
    unfold J at hj
    split at hj
    · assumption
    exact (lt_irrefl _ hj).elim) hg' hn
  rw [he,seg_add,seg_add]
  refine add_le_add ?_ ((le_div_iff₀' (by norm_num : (0:ℝ) < 0.6146)).mpr hj)
  unfold overhead
  linarith only [hb,hu,seg_mono h.ppos (le_refl 0) (by omega : N ≤ N+1024),
    seg_mono h.qpos (le_refl 0) (by omega : N ≤ N+1024)]

end StandardMapModerateThreshold.Balance
