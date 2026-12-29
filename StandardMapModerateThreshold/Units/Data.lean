module

public import StandardMapModerateThreshold.Units.Tree

/-!
# Witnesses for the normalized first arm
-/

@[expose] public noncomputable section

namespace StandardMapModerateThreshold.Units

open Real MeasureTheory Set Filter Flow
open OAI.StandardMapEntropy hiding cosine
open scoped Topology ENNReal

variable {k x B : ℝ}

open Gauge (unit unit_val)
open Beam

def cuts : Tree :=
  .split 276000
    (.split 108500
      (.split 71000
        (.split 57000
          (.direct ⟨36000, ⟨⟨201789, 129361⟩, ⟨223215, 143323⟩, ⟨249310, 160424⟩, ⟨281786, 181876⟩⟩, ⟨293108, 556970⟩⟩)
          (.direct ⟨36000, ⟨⟨252477, 162507⟩, ⟨279836, 180582⟩, ⟨313157, 202804⟩, ⟨354627, 230834⟩⟩, ⟨265207, 481350⟩⟩))
        (.split 91000
          (.direct ⟨36000, ⟨⟨325878, 211356⟩, ⟨362172, 235984⟩, ⟨406374, 266505⟩, ⟨461388, 305467⟩⟩, ⟨223923, 381940⟩⟩)
          (.direct ⟨39000, ⟨⟨391059, 255859⟩, ⟨435614, 287065⟩, ⟨489878, 326151⟩, ⟨557413, 376896⟩⟩, ⟨196544, 320842⟩⟩)))
      (.split 159000
        (.split 115000
          (.direct ⟨43500, ⟨⟨415496, 272885⟩, ⟨463225, 306790⟩, ⟨521354, 349475⟩, ⟨593699, 405375⟩⟩, ⟨185135, 296148⟩⟩)
          (.middle ⟨18000000, 64500, ⟨112014, 144530⟩, ⟨267465, 487147⟩⟩))
        (.split 232500
          (.middle ⟨15500000, 76500, ⟨117542, 155719⟩, ⟨250325, 444207⟩⟩)
          (.split 271000
            (.middle ⟨11750000, 102000, ⟨130900, 182887⟩, ⟨213431, 358177⟩⟩)
            (.middle ⟨11250000, 111000, ⟨137404, 196196⟩, ⟨196525, 320800⟩⟩)))))
    (.split 313500
      (.split 286000
        (.split 279500
          (.upper ⟨127500, ⟨⟨144457, 210698⟩, ⟨183549, 292745⟩⟩, ⟨239262, 417628⟩⟩)
          (.upper ⟨127500, ⟨⟨144457, 210698⟩, ⟨183549, 292745⟩⟩, ⟨238879, 416722⟩⟩))
        (.split 296500
          (.upper ⟨127500, ⟨⟨144457, 210698⟩, ⟨183549, 292745⟩⟩, ⟨237584, 413662⟩⟩)
          (.upper ⟨127500, ⟨⟨144457, 210698⟩, ⟨183549, 292745⟩⟩, ⟨235924, 409755⟩⟩)))
      (.split 375500
        (.split 339500
          (.upper ⟨129000, ⟨⟨145701, 213264⟩, ⟨185278, 296455⟩⟩, ⟨235819, 409507⟩⟩)
          (.upper ⟨130500, ⟨⟨146946, 215834⟩, ⟨187008, 300177⟩⟩, ⟨234252, 405833⟩⟩))
        (.split 421000
          (.upper ⟨132000, ⟨⟨148191, 218407⟩, ⟨188740, 303910⟩⟩, ⟨231759, 400018⟩⟩)
          (.split 472500
            (.upper ⟨135000, ⟨⟨150684, 223565⟩, ⟨192208, 311412⟩⟩, ⟨230550, 397208⟩⟩)
            (.upper ⟨141000, ⟨⟨155676, 233929⟩, ⟨199162, 326566⟩⟩, ⟨216508, 365097⟩⟩)))))

theorem checked : cuts.valid (unit 50000) half := by decide +kernel

theorem equal {k B : ℝ} (u v : Arm k B) (hK : K k ≤ 10000) (hu : u.ρ = 0.5)
    (hv : v.ρ ∈ Icc 0.05 0.5) (w x : ℝ) (hx : Centered x) : Gap u v w x := by
  exact Tree.sound cuts _ _ checked u v hK hu hv
    (by rw [half_eq,show (unit 50000).val = 0.05 by norm_num [unit_val]]; exact hv) w x hx

end StandardMapModerateThreshold.Units
