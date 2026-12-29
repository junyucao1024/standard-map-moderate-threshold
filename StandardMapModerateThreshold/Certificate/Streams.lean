module

public import StandardMapModerateThreshold.Certificate.Eval

/-!
# Compact witnesses for the uniform strip estimate

Each trim is stored as four five-digit words in the order upper right,
upper left, lower right, lower left (most significant first). An absent
pair is 0. For a present pair, 1 keeps the original endpoint and
2 + 10001 r + x asks for rule r at x. Rules are C,c,D,d,E,e in order.
The decoder only builds plans. Every test still goes through the same
integer evaluator and every payment through its real soundness theorem.
-/

@[expose] public section

namespace StandardMapModerateThreshold.Cert.Packed

def unpackRule (n : ℕ) : Rule :=
  ⟨if n < 2 then .c else if n < 4 then .d else .e, n % 2 == 0⟩

def unpackCut (n : ℕ) : Cut :=
  if n < 2 then .keep else .test (unpackRule ((n-2)/10001)) ((n-2)%10001 : ℕ)

def unpackPair (n : ℕ) : Option (Cut × Cut) :=
  if n = 0 then none else some (unpackCut (n%100000),unpackCut (n/100000))

def trim (n : ℕ) (p : Plan) : Plan :=
  .trim (unpackPair (n%10000000000)) (unpackPair (n/10000000000)) p

end StandardMapModerateThreshold.Cert.Packed

/-!
## Bounded-depth decoding of the two-dimensional search certificates

Four tags distinguish x and y cuts, an empty plan and a leaf with
a payload. The cut records the number of bits of the first branch.
Leaves use the same four-word trim as in Packed, read low to high.
Every decoded tree is checked by total. Truncated or malformed input
can never bypass the verification of the resulting payment.
-/

namespace StandardMapModerateThreshold.Cert.Packed

def closing (a : ℕ) : Plan :=
  if a < 1 then .stop
  else if a < 5 then .secant ((a-1)%2 == 1) ((a-1)/2 == 1)
  else if a < 17 then .discard ((a-5)%2 == 1) (unpackRule ((a-5)/2))
  else .cross ((a-17)%2 == 1) (unpackCut (((a-17)/2)%100000)) (unpackCut ((a-17)/200000))

def chain (a : ℕ) : Plan :=
  let x := a/4
  let y := x/100000000000000000000
  let z := y/100000000000000000000
  if a%4 == 0 then closing x
  else trim (x%100000000000000000000) (if a%4 == 1 then closing y
    else trim (y%100000000000000000000) (if a%4 == 2 then closing z else trim z .stop))

def read (x : ℕ) : ℕ → Tree
  | 0 => .leaf .stop
  | n+1 =>
    let tag := x%4
    if tag == 0 then .leaf .stop
    else if tag == 1 then .leaf (chain (x/4))
    else
      let cut : ℤ := ((x/4%262144 : ℕ) : ℤ) - 32768
      let w := x/1048576%16384
      let data := x/17179869184
      let l := read (data%(2^w)) n
      let r := read (data >>> w) n
      if tag == 2 then .x cut l r else .y cut l r

end StandardMapModerateThreshold.Cert.Packed
