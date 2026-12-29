module

public import StandardMapModerateThreshold.Charts.Sample

/-!
# Reversal of the physical peak

The two ways of reading are related by a measure-preserving involution.
No choice of a witness has to be measurable.
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Charts

open MeasureTheory OAI.StandardMapEntropy

def rev (k : ℝ) (z : Torus) : Torus := (z.1,2 • z.1+kick k z.1-z.2)

theorem rev_involutive (k : ℝ) : Function.Involutive (rev k) := by
  intro z
  simp [rev]

theorem rev_preserving (k : ℝ) : MeasurePreserving (rev k) area area :=
  (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp (measurePreserving_torusStep k)

theorem rev_iter (k : ℝ) (z : Torus) (i : ℤ) :
    torusIter k i (rev k z) = rev k (torusIter k (-i) z) := by
  have hm (y : Torus) : torusIter k (-1) y = (torusStep k).symm y := by
    unfold torusIter
    rw [zpow_neg_one]
    rfl
  have hp (y : Torus) : torusIter k 1 y = torusStep k y := by
    unfold torusIter
    rw [zpow_one]
  induction i using Int.induction_on with
  | zero => simp
  | succ i h =>
    rw [add_comm,neg_add,torusIter_add,torusIter_add,h,hp,hm]
    simp [rev,recurrenceMap]
  | pred i h =>
    rw [sub_eq_add_neg,add_comm,neg_add,neg_neg,torusIter_add,torusIter_add,h,hp,hm]
    simp [rev,recurrenceMap]

theorem rev_q (k : ℝ) (z : Torus) (i : ℤ) :
    q k (rev k z) i = q k z (-i) := by rw [q,rev_iter]; rfl

theorem rev_snd (k : ℝ) (z : Torus) : (rev k z).2 = q k z 1 := by
  rw [← prev k,rev_q,neg_neg]

theorem rev_v (k : ℝ) (z : Torus) (i : ℤ) :
    v k (rev k z) i = v k z (-i) := by rw [v,rev_q]; rfl

variable {k u s r d b x a c : ℝ} {j : ℕ} {z : Torus}

theorem rev_peak (h : z ∈ R5 k) : rev k z ∈ R5 k := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => f (-i), by simpa using hf.1,fun i hl hr =>
    hf.2.1 _ (by omega) (by omega),?_⟩
  intro i hl hr
  rw [residual,rev_v,show -(i-1) = -i+1 by omega,show -(i+1) = -i-1 by omega,
    sub_right_comm]
  exact hf.2.2 _ (by omega) (by omega)

theorem Turn.rev_loc (t : Turn k j u s r d b)
    (he : c+parity j*a = b*(Cert.phase (K k) (2*u) x-d)) :
    rev k (loc k u s r x a) = loc k u s (parity j*r) x c :=
  Prod.ext rfl ((rev_snd _ _).trans (t.forward he))

theorem loc_neg (k u s r x a : ℝ) : loc k (-u) s r (-x) (-a) = loc k u s r x a := by
  simp [loc,pt,lift]

theorem Turn.rev_loc_odd (t : Turn k j u s r d b)
    (hp : parity j = -1) (he : c-a = b*(Cert.phase (K k) (2*u) x-d)) :
    rev k (loc k u s r x a) = loc k (-u) s (-r) (-x) (-c) := by
  rw [t.rev_loc (c := c) (by rw [hp,neg_one_mul,← sub_eq_add_neg,he]),hp,neg_one_mul,loc_neg]

end StandardMapModerateThreshold.Charts
