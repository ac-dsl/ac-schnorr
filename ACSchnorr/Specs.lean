/-
# Schnorr signatures, specified

Everything here is written in ac-lang; nothing here is proved.

1. `sign_then_verify_secure` (`ACSchnorr.Lib.SignThenVerify`): Schnorr, from registered keys and a
   random oracle, is an ideal signing service as far as it is unforgeable (`euf`); ideal signatures
   and a wire are an authenticated channel.
2. `dlog`: the discrete logarithm, as a pair of resources — a guess at the secret scalar is checked,
   or never accepted.
3. `duplex`, `fleet`: the channel twice, and `t` times; proved from `sign_then_verify_secure`'s proof.

How strong the channel is, in bits, is `ACSchnorr.Strength`.
-/
import ACSchnorr.Lib.SignThenVerify

open AcSpec ACStd

noncomputable section

namespace ACSchnorr

model ACClassical.KlPMF

variable (F G M : Type) [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
  [DecidableEq G] [DecidableEq M] (g : G)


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

/-! ## Composing further

The channel twice side by side (`duplex`), and `t` times (`fleet`). A pipeline claim is a step like
any other, so both are proved from `sign_then_verify_secure`'s own proof. -/

variable (t : ℕ)

protocol duplex := sign_then_verify_secure || sign_then_verify_secure

claim duplex_secure :
  [ [ [ reg₁ : KEYREG, ro₁ : RO ], wire₁ : WIRE (M × (G × F)) ],
    [ [ reg₂ : KEYREG, ro₂ : RO ], wire₂ : WIRE (M × (G × F)) ] ]  -[ duplex ]->
  [ chan₁ : CHANNEL M, chan₂ : CHANNEL M ]

protocol fleet := sign_then_verify_secure ^ t

claim fleet_secure :
  [ ws : [ [ reg : KEYREG, ro : RO ], wire : WIRE (M × (G × F)) ] ^ t ]  -[ fleet ]->
  cs : [ chan : CHANNEL M ] ^ t

theorem duplex_holds (h : sign_then_verify_secure.statement F G M g) : duplex_secure.statement F G M g :=
  duplex_secure.proof F G M g h

theorem fleet_holds (h : sign_then_verify_secure.statement F G M g) : (fleet_secure.statement F G M g t) :=
  fleet_secure.proof F G M g t h

end ACSchnorr
