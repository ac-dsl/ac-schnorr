/-
# Schnorr's algorithms, as classical code

The scalar field `F` acts on the group `G`, with generator `g`; messages are `M`. Key generation
draws the secret scalar; signing commits to a fresh `r`, takes the challenge from the hash at
`(m, r • g)`, and responds; verification recomputes the challenge and checks `z • g = R + c • pk`.
Each is ac-lang classical code (`Eff`), the hash a question at `CIface.oracle (M × G) F`, so the
resources of `ACSchnorr.Lib` run them as written (`x <- sign g pk sk m using table`). They are
VCVio's Schnorr (`Schnorr.signature`), checked in `ACSchnorr.VCVio`.
-/
import ACLang
import ACClassical.KlPMF

open ACLang ACClassical

noncomputable section

namespace ACSchnorr

variable {F G M : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] (g : G)

/-- **Key generation**: `sk ←$ F`, `pk = sk • g`. -/
def keygen : Eff (CIface.empty (C := KlPMF)) (G × F) := do
  let sk ← Eff.uniform F
  pure (sk • g, sk)

/-- **Signing**: `r ←$ F`, `c = H(m, r • g)`, the signature `(r • g, r + c · sk)`. -/
def sign (_pk : G) (sk : F) (m : M) : Eff (CIface.oracle (C := KlPMF) (M × G) F) (G × F) := do
  let r ← Eff.uniform F
  let c ← Eff.query () (m, r • g)
  pure (r • g, r + c * sk)

/-- **Verification**: `c = H(m, R)`; accept when `z • g = R + c • pk`. -/
def verify [DecidableEq G] (pk : G) (m : M) (s : G × F) :
    Eff (CIface.oracle (C := KlPMF) (M × G) F) Bool := do
  let c ← Eff.query () (m, s.1)
  pure (decide (s.2 • g = s.1 + c • pk))

end ACSchnorr
