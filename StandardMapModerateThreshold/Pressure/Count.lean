module

public import StandardMapModerateThreshold.Pressure.Trade

/-!
# Ordered exclusions imply the paired probability bound
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Pressure

open Later Real MeasureTheory Set Filter OAI.StandardMapEntropy Motion Flow
open scoped Topology ENNReal

variable {k x y z s t u v : ℝ} {q w : Plane} {i j n : ℕ} {hk : 10000 ≤ K k}

open Zoom Carry Decay Cover

variable {a b d m r : ℝ} {l : ℕ}

def test (k x a b : ℝ) (j l : ℕ) (y e d r : ℝ) :=
  ∀ s, y ∈ Icc (s-e) (s+r+e) →
    ∃ J : ℝ → ℝ, Pay J ∧ (∫ u in Ico s (s+r), J u) ≤ (0.968-d)*r ∧
      ∀ z ∈ Ico a b, success k x j l z → ∀ w ∈ Ico s (s+r), |w-z| ≤ d*r+e → 1 ≤ J w

structure Tests (k x a b : ℝ) (i j l : ℕ) (m d y : ℝ) (V : ℕ → ℝ) : Prop where
  floor : ∀ n : ℕ, 3*n+loss k x j l y < 1468 → m ≤ V n
  cap : 3*(0:ℝ)+loss k x j l y < 1468 → V 0 ≤ 0.001*(b-a)
  step : ∀ n : ℕ, 3*(↑(n+1:ℕ):ℝ)+loss k x j l y < 1468 → 1.0001 * V (n+1) ≤ d*V n
  bound : ∀ n : ℕ, 3*n+loss k x j l y < 1468 →
    test k x a b j l y (3*mesh (base k) i) d (V n)

def Exclusions (hk : 10000 ≤ K k) :=
  ∀ ⦃x t a b : ℝ⦄ ⦃i j l : ℕ⦄, Duo hk x t a b i j l →
    ∃ m d : ℝ, 0 < m ∧ 0 < d ∧ ∀ y ∈ Ico a b, success k x j l y →
      ∃ V, Tests k x a b i j l m d y V

theorem member (ha : 0 < audit k x a b i j l z) : z ∈ set k x a b i j l := by
  by_contra hh
  rw [audit,indicator_of_notMem hh] at ha
  exact lt_irrefl _ ha

theorem shield (ht : test k x a b j l y (3*mesh (base k) i) d r)
    (hz : z ∈ Icc s u) (hu : u ≤ s+r) (hd : |y-z| < 3*mesh (base k) i) :
    Shield (audit k x a b i j l) s u r d 0.968 := by
  obtain ⟨f,hf,hm,he⟩ := ht s
    ⟨by linarith only [hz.1,(abs_lt.mp hd).1],by linarith only [hz.2,hu,(abs_lt.mp hd).2]⟩
  refine ⟨f,hf,hm,?_⟩
  intro w _ hw v hv h
  obtain ⟨q,hq,hq',hn⟩ := member hw
  refine he q hq hq' v hv ((abs_sub_le _ w _).trans (add_le_add h ?_))
  rw [abs_sub_comm]; exact hn.le

theorem ordered (h : Duo hk x t a b i j l) (hm : 0 < m) (hd : 0 < d)
    (he : ∀ y ∈ Ico a b, success k x j l y → ∃ V, Tests k x a b i j l m d y V) :
    (∫ z in Ico a b, audit k x a b i j l z) ≤ 1.001*(b-a) := by
  let f := audit k x a b i j l
  have hh (z : ℝ) : ∃ V : ℕ → ℝ, ∀ n, z ∈ Ico a b → 1 < balance f 0.968 n z →
      m ≤ V n ∧ (n = 0 → V n ≤ 0.001*(b-a)) ∧
      (n ≠ 0 → 1.0001*V n ≤ d*V (n-1)) ∧
      ∀ s u, z ∈ Icc s u → u ≤ s + V n → Shield f s u (V n) d 0.968 := by
    by_cases hz : z ∈ Ico a b ∧ 1 < f z
    · have h₀ : 1 < balance f 0.968 0 z := by simpa [balance] using hz.2
      have hl (n : ℕ) (ha : 1 < balance f 0.968 n z) : n < 490 := by
        obtain ⟨y,_,_,_,ht⟩ := witness h hz.1 ha
        have : (n:ℝ) < 490 := by linarith only [ht,loss_nn k x j l y]
        exact_mod_cast this
      let N := Nat.findGreatest (fun n => 1 < balance f 0.968 n z) 490
      have ha : 1 < balance f 0.968 N z := Nat.findGreatest_spec (P := fun n => 1 < balance f 0.968 n z) (Nat.zero_le 490) h₀
      obtain ⟨y,hy,hs,hyz,hp⟩ := witness h hz.1 ha
      obtain ⟨V,hv⟩ := he y hy hs
      refine ⟨V,fun n _ hu => ?_⟩
      have hn : n ≤ N := Nat.le_findGreatest (P := fun n => 1 < balance f 0.968 n z) (hl n hu).le hu
      have ht : 3*n+loss k x j l y < 1468 :=
        lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
          (by norm_num : (0:ℝ) ≤ 3)) _) hp
      refine ⟨hv.floor _ ht,?_,?_,fun s u hz hu => shield (hv.bound n ht) hz hu hyz⟩
      · rintro rfl
        exact hv.cap (by simpa using ht)
      intro hn
      cases n with
      | zero => contradiction
      | succ n => exact hv.step n ht
    refine ⟨fun _ => 0,fun n hz' he => (hz ⟨hz',?_⟩).elim⟩
    exact he.trans_le (mul_le_of_le_one_left ((paid_audit hk x a b i j l).nn z)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  choose V hV using hh
  have ho : Ordered f a b m d 0.968 (fun n z => V z n) 490 := by
    refine ⟨paid_audit hk _ _ _ _ _ _,by norm_num,by norm_num,hd,hm,?_,?_,?_,?_⟩
    · intro z hz
      apply le_of_not_gt
      intro he
      obtain ⟨y,_,_,_,ht⟩ := witness h hz he
      norm_num at ht
      linarith only [ht,loss_nn k x j l y]
    · intro n _ z hz he; exact (hV z n hz he).1
    · intro n _ z hz he; exact (hV z (n+1) hz he).2.2.1 (by omega)
    intro n _ z hz he s u _ _ hz' _ hu _
    exact (hV z n hz he).2.2.2 s u hz' hu
  have ha := ho.bound h.ab.le (mul_pos (by norm_num : (0:ℝ) < 0.001) (sub_pos.mpr h.ab))
    (fun z hz he => (hV z 0 hz (by simpa [balance] using he)).2.1 rfl)
  exact ha.trans_eq (by ring)

theorem Exclusions.rare (hx : Exclusions hk) : Rare hk := by
  intro x t a b i j l h
  obtain ⟨m,d,hm,hd,he⟩ := hx h
  let E := set k x a b i j l
  let J := E.indicator (fun _ => (1:ℝ))
  have hj : Pay J := (pay_const zero_le_one).ind (open_set _ _ _ _ _ _ _).measurableSet
  refine ⟨J,hj,?_,?_⟩
  · have hf := paid_audit hk x a b i j l
    have ht := paid_total hk x j l
    have h₁ := ordered h hm hd he
    have h₂ := total_price h
    have hb (z : ℝ) : 14*J z ≤ audit k x a b i j l z + 0.144*total k x j l z := by
      by_cases hz : z ∈ E
      · rw [show J z = 1 from indicator_of_mem hz _,audit,indicator_of_mem hz,mul_one]
        exact sub_le_iff_le_add.mp (le_max_right _ _)
      rw [show J z = 0 from indicator_of_notMem hz _,mul_zero]
      exact add_nonneg (hf.nn _) (mul_nonneg (by norm_num) (ht.nn _))
    have h₃ := integral_mono (μ := volume.restrict (Ico a b))
      (Integrable.const_mul (hj.int_on measure_Ico_lt_top.ne) _)
      (Integrable.add (hf.int_on measure_Ico_lt_top.ne)
        (Integrable.const_mul (ht.int_on measure_Ico_lt_top.ne) _)) hb
    simp only [Pi.add_apply] at h₃
    rw [integral_const_mul,integral_add (hf.int_on measure_Ico_lt_top.ne)
        (Integrable.const_mul (ht.int_on measure_Ico_lt_top.ne) _),integral_const_mul] at h₃
    linarith only [h₁,h₂,h₃,h.ab]
  intro y hy hs z _ hz
  have ht : z ∈ E := ⟨y,hy,hs,hz.trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) (pw_pos _ _))⟩
  exact (show J z = 1 from indicator_of_mem ht _).ge

end StandardMapModerateThreshold.Pressure
