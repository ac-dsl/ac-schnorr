/-
# Schnorr signatures, specified

Everything here is written in ac-lang; nothing here is proved.

1. `sign_then_verify_secure` (`ACSchnorr.Lib.SignThenVerify`): Schnorr, from registered keys and a
   random oracle, is an ideal signing service as far as it is unforgeable (`euf`); ideal signatures
   and a wire are an authenticated channel.
2. `dlog`: the discrete logarithm, as a pair of resources — a guess at the secret scalar is checked,
   or never accepted.
3. `duplex`, `fleet`: not yet (below).

How strong the channel is, in bits, is `ACSchnorr.Strength`.
-/
import ACSchnorr.Lib.SignThenVerify

open AcSpec

noncomputable section

namespace ACSchnorr

model ACClassical.KlPMF

variable (F G M : Type) [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
  [DecidableEq G] [DecidableEq M] (g : G)

set_option linter.unusedSectionVars false  -- generated proofs take the setting's instances (ac-lang)

/-! ## The discrete logarithm, as an assumption -/

resource DLOG where
  -- A secret scalar and its image under the generator. A guess at the scalar is checked.
  interface P
    Challenge => Point G
    Guess F   => Verdict Bool
  state x : F <-$ uniform F
  rule challenge: on P.Challenge do reply P.Point (x • g)
  rule guess:     on P.Guess y do reply P.Verdict (decide (y = x))

resource DLOGIDEAL := DLOG with
  rule guess: on P.Guess _ do reply P.Verdict false      -- never accepts a guess

-- A search assumption is a pair of resources: telling them apart is finding the logarithm.
assumption dlog : eps_dlog := DLOG ~[eps_dlog] DLOGIDEAL

/-! ## Composing further: not yet

AC_Schnorr also had `duplex := sign_then_verify_secure || sign_then_verify_secure` and
`fleet := sign_then_verify_secure ^ t`. Both are written as before, and both fail in ac-lang's
pipeline proof today (`AGENTS.md`, findings): at `‖` the composite blocking converters do not close
by `sysq`; at `^`, `pow_comp` needs the composite's sealed blocking converter
(`sign_then_verify_secure.zeta`) unfolded. -/

end ACSchnorr
