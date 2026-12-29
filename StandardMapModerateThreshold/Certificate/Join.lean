module

public import StandardMapModerateThreshold.Certificate.Streams

/-!
# Combining bounded checks of the rectangle evaluator

These lemmas let the kernel release the working data of a subtree
before checking its neighbour. They leave the tree and its total unchanged.
-/

@[expose] public section

namespace StandardMapModerateThreshold.Cert.Packed

variable {m : Mode} {D X Y : Iv} {a b c : ℤ} {u v : Tree} {p q : ℕ}

theorem addX (l : total m D u ⟨a,c⟩ Y = p) (r : total m D v ⟨c,b⟩ Y = q) :
    total m D (.x c u v) ⟨a,b⟩ Y = p+q := by
  rw [total]
  exact congrArg₂ Nat.add l r

theorem addY (l : total m D u X ⟨a,c⟩ = p) (r : total m D v X ⟨c,b⟩ = q) :
    total m D (.y c u v) X ⟨a,b⟩ = p+q := by
  rw [total]
  exact congrArg₂ Nat.add l r

end StandardMapModerateThreshold.Cert.Packed
