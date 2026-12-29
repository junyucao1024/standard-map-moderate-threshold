module

public import StandardMapModerateThreshold.Relay.Bet
public import StandardMapModerateThreshold.Zoom.Early

/-!
# The early charge on every initial interval and both arms
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Relay

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open scoped Topology ENNReal

variable {k x y t a b r s B : ℝ} {i j n : ℕ} {hk : 1550 ≤ K k}
variable {g : ℝ → ℝ} {F : Point → ℝ}

open Decay (slice)
open Motion Glide Lens Slope
open scoped Classical
variable {c : ℕ → ℝ}

open Decay (left right)
open Zoom (pay_sum)

def Counts (hk : 1550 ≤ K k) (U : Torus) (A : ℕ) (W : ℝ) :=
  ∀ n ≤ A, ∑ i ∈ Finset.range n, (orbitTrack hk U).quota i * early hk U i ≤ 0.0251*n + W

theorem Counts.pos {U : Torus} {A : ℕ} {W : ℝ} (h : Counts hk U A W) : 0 ≤ W := by
  simpa using h 0 (Nat.zero_le _)

def Early (hk : 1550 ≤ K k) :=
  ∀ (x a b : ℝ), firstSize (base k) ≤ b-a →
    ∀ A, ∃ W, Pay W ∧ (∀ t ∈ Ico a b,
      Counts hk (left (slice x t)) A (W t)) ∧
      (∫ t in Ico a b, W t) ≤ 170.2*(b-a)

theorem Early.reflect (h : Early hk) (x : ℝ) (hab : firstSize (base k) ≤ b-a) (B : ℕ) :
    ∃ V, Pay V ∧ (∀ t ∈ Ico a b, Counts hk (right k (slice x t)) B (V t)) ∧
      (∫ t in Ico a b, V t) ≤ 170.2*(b-a) := by
  let c := phi k x
  have he : c-a-(c-b) = b-a := by abel
  obtain ⟨W,hw,hr,ht⟩ := h x (c-b) (c-a) (by rwa [he]) B
  let V := fun t => W (c-t)
  let Z := (Ioi a).piecewise V (fun _ => (B:ℝ))
  have hv : Pay V := hw.comp (measurable_const.sub measurable_id)
  have hz : Pay Z := Decay.paid_piece hv (pay_const (Nat.cast_nonneg _)) measurableSet_Ioi
  refine ⟨Z,hz,fun t ht' => ?_,?_⟩
  · rcases ht'.1.eq_or_lt with rfl|hl
    · rw [show Z a = (B:ℝ) from piecewise_eq_of_notMem _ _ _ (show a ∉ Ioi a from lt_irrefl _)]
      intro n hn
      have hu (j : ℕ) :
          (orbitTrack hk (right k (slice x a))).quota j * early hk (right k (slice x a)) j ≤ 1 := by
        have hn := (orbitTrack hk (right k (slice x a))).quota_le j
        unfold early; split <;> simp [hn]
      have hh := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hu i)
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hh
      linarith only [hh,show (n:ℝ) ≤ B by exact_mod_cast hn,Nat.cast_nonneg (α := ℝ) n]
    have hr' := hr (c-t) ⟨sub_le_sub_left ht'.2.le _,sub_lt_sub_left hl _⟩
    have hs : right k (slice x t) = left (slice x (c-t)) := by
      rw [right,Decay.slice,← liftProjection_iter,liftIter,zpow_one]; rfl
    rw [hs,show Z t = V t from piecewise_eq_of_mem _ _ _ (show t ∈ Ioi a from hl)]
    exact hr'
  have hl : a ≤ b := sub_nonneg.mp ((pw_pos _ _).le.trans hab)
  have hh : (∫ t in Ico a b, Z t) = ∫ t in Ico a b, V t := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm,setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht =>
      piecewise_eq_of_mem _ _ _ (show t ∈ Ioi a from ht.1))
  rw [hh]
  unfold V
  rw [setIntegral_congr_set Ico_ae_eq_Ioc,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_of_le (sub_le_sub_left hl _),
    setIntegral_congr_set Ico_ae_eq_Ioc.symm]
  rwa [he] at ht

def group (A r : ℕ) := (Finset.range A).filter (fun i => i%51 = r)

theorem grouped (A r : ℕ) : sparse (group A r) := by
  intro i hi j hj hij
  have he := (Finset.mem_filter.mp hi).2
  have he' := (Finset.mem_filter.mp hj).2
  omega

theorem earnings_sum (hk : 1550 ≤ K k) (x y : ℝ) {A n : ℕ} (hn : n ≤ A) :
    ∑ r ∈ Finset.range 51, earnings hk x (group A r) n y =
      ∑ i ∈ Finset.range n, (orbitTrack hk (left (slice x y))).quota i * early hk (left (slice x y)) i - 0.0251*n := by
  have hh := Finset.sum_fiberwise_of_maps_to (s := Finset.range A) (t := Finset.range 51)
    (g := fun i => i%51) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i (by decide)))
    (fun i => if i < n then flag hk x i y-0.0251 else 0)
  have ht : (Finset.range A).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_range,Finset.mem_filter]
    omega
  unfold earnings group
  rw [hh,← Finset.sum_filter,ht,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_comm (n:ℝ)]
  rfl

theorem early_bound (hK : K k ≤ 10000) (hk : 1550 ≤ K k) (x : ℝ) (hab : firstSize (base k) ≤ b-a)
    (A : ℕ) :
    ∃ W, Pay W ∧ (∀ t, Counts hk (left (slice x t)) A (W t)) ∧
      (∫ t in Ico a b, W t) ≤ 170.2*(b-a) := by
  choose F hp hc hi using fun r => premium hK hk x hab (grouped A r)
  refine ⟨_,pay_sum hp (Finset.range 51),fun y n hn => ?_,?_⟩
  · rw [← sub_le_iff_le_add',← earnings_sum hk _ _ hn]
    exact Finset.sum_le_sum (fun r _ => hc r n y)
  rw [integral_finsetSum _ (fun r _ => (hp r).int_on measure_Ico_lt_top.ne)]
  apply (Finset.sum_le_sum (s := Finset.range 51) (fun r _ => hi r)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  norm_num
  linarith only [hab,show 0 < firstSize (base k) from pw_pos _ _]

theorem early_payment (hK : K k ≤ 10000) (hk : 1550 ≤ K k) : Early hk := by
  intro x a b hab A
  obtain ⟨W,hw,hc,hi⟩ := early_bound hK hk x hab A
  exact ⟨W,hw,fun t _ => hc t,hi.trans (by
    linarith only [hab,show 0 < firstSize (base k) from pw_pos _ _])⟩

end StandardMapModerateThreshold.Relay
