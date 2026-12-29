module

public import StandardMapModerateThreshold.Spill.Terminal
public import StandardMapModerateThreshold.Finish.Trace

/-!
# Testing the cone and the terminal window
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Spill

open Real MeasureTheory Set Filter OAI.StandardMapEntropy Flow
open Motion hiding slope tol target
open scoped Topology ENNReal

variable {k : ℝ} {n : ℕ} {hk : 1550 ≤ K k}
variable {p : Plane}

open Prism

local notation "μ₀" => OAI.StandardMapEntropy.area

def future (k : ℝ) (n : ℕ) (p : Point) :=
  scan k (n+128) p + finalCheck k (n-1) p + Finish.extra k (max 8 n) p

theorem future_trace (hk : 1550 ≤ K k) (hu : K k ≤ 10000) (hn : n ≤ 2212) :
    Zoom.Trace 0.2 (future k n) 0.042001 0.042161 := by
  have hn' : ((n+128:ℕ):ℝ) ≤ 2340 := by exact_mod_cast (show n+128 ≤ 2340 by omega)
  apply (Later.add (Later.add (scan_trace hk (n+128))
    (final_trace hk (n-1))) (Finish.trace hk hu (le_max_left 8 n))).mono le_rfl <;> linarith only [hn']

theorem future_nn (hk : 1550 ≤ K k) (n : ℕ) (p : Point) : 0 ≤ future k n p :=
  add_nonneg (add_nonneg ((scan_trace hk _).pay.nn p) ((final_trace hk _).pay.nn p))
    ((Finish.paid hk _).nn p)

theorem future_ok (hk : 1550 ≤ K k) (hl : 9 ≤ n) (hs : start k p)
    (ht : future k n p < 1) :
    Clear k p (n+128) ∧ 0.51 < depth k p (n-1) ∧
      30.2 < depth k p (n-1) * depth k p n ∧
      Finish.cost (Finish.raw k n p) ≤ future k n p := by
  have ha := (scan_trace hk (n+128)).pay.nn p
  have hb := (final_trace hk (n-1)).pay.nn p
  have hc := (Finish.paid hk n).nn p
  unfold future at ht ⊢
  rw [max_eq_right (by omega : 8 ≤ n)] at ht ⊢
  have he := clear_of_lt hk hs (by linarith only [hb,hc,ht] : scan k (n+128) p < 1)
  have hh := final_ok hk (he.pass hs (show 8 ≤ n-1 by omega) (by omega))
    (he.pass hs (by omega) (by omega)) (by linarith only [ha,hc,ht])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
  refine ⟨he,hh.1,hh.2,?_⟩
  have hp := he.pass hs (by omega : 8 ≤ n+128) le_rfl
  apply le_trans _ (le_add_of_nonneg_left (add_nonneg ha hb))
  rw [Finish.extra,indicator_of_mem hp]

end StandardMapModerateThreshold.Spill
