/-
# Sign, then verify

Two steps, and the pipeline they make (ported from AC_DSL's library):

1. `sig_scheme_secure`: Schnorr's scheme, with registered keys and a random oracle, builds the
   ideal signing service, as far as it is unforgeable: the error is `euf`'s, at the
   distinguisher with the reduction `rho` absorbed.
2. `authenticate_secure`: ideal signatures and an insecure wire build an authenticated channel,
   exactly.

`sign_then_verify` is the first on the keys and the oracle, the wire carried along, then the second.
-/
import ACSchnorr.Lib.Signature
import ACSchnorr.Lib.Channel

open AcSpec

noncomputable section

namespace ACSchnorr

model ACClassical.KlPMF

variable (F G M : Type) [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
  [DecidableEq G] [DecidableEq M] (g : G)

set_option linter.unusedSectionVars false  -- generated proofs take the setting's instances (ac-lang)

protocol sig_scheme where
  assumes reg : KEYREG
  assumes ro  : RO
  builds  sig : SIG
  converter alice at A :=
    on out.Sign m =>
      (pk, sk) <- reg.KeyPair
      s <- sign g pk sk m using ro
      reply out.Signature s
  converter bob at B :=
    on out.Verify (m, s) =>
      pk <- reg.PublicKey
      ok <- verify g pk m s using ro
      reply out.Verdict ok

claim sig_scheme_secure :
  [ reg : KEYREG, ro : RO ]  -[ sig_scheme, eps via rho ]->  sig : SIG
  available within eps via rhoA
where
  simulator sim :=
    on out.reg.PublicKey => k <- sig.PublicKey
                            reply out.reg.Key k
    on out.ro.Hash x => y <- sig.Hash x
                        reply out.ro.Value y
  reduction rho to [ game : SIGREAL ] :=
    on out.A.Sign m => s <- game.Sign m
                       reply out.A.Signature s
    on out.B.Verify (m, s) => ok <- game.Valid (m, s)
                              reply out.B.Verdict ok
    on out.reg.PublicKey => k <- game.PublicKey
                            reply out.reg.Key k
    on out.ro.Hash x => y <- game.Hash x
                        reply out.ro.Value y
  reduction rhoA to [ game : SIGREAL ] :=
    on out.A.Sign m => s <- game.Sign m
                       reply out.A.Signature s
    on out.B.Verify (m, s) => ok <- game.Valid (m, s)
                              reply out.B.Verdict ok

protocol authenticate where
  assumes sig  : SIG
  assumes wire : WIRE (M × (G × F))
  builds  chan : CHANNEL M
  converter alice at A :=
    on out.Send m =>
      s <- sig.Sign m
      wire.Put (m, s)
      reply out.Sent
  converter bob at B :=
    on out.Receive =>
      x <- wire.Take
      when x is none: reply out.Got none
      let (m, s) := x value
      ok <- sig.Verify (m, s)
      when not ok: reply out.Got none
      reply out.Got (some m)

claim authenticate_secure :
  [ sig : SIG, wire : WIRE (M × (G × F)) ]  -[ authenticate, 0 ]->  chan : CHANNEL M
where
  simulator sim :=
    state (pk, sk) : G × F <-$ keygen g
    state shown : List (M × (G × F)) := []
    state table : Map (M × G) F := empty
    on out.sig.PublicKey => reply out.sig.Key pk
    on out.sig.Hash x =>
      when x not in table: table[x] <-$ uniform F
      reply out.sig.Value table[x]
    on out.wire.Read =>
      ms <- chan.Read
      for m in ms drop (shown length):
        s <- sign g pk sk m using table
        shown := shown push (m, s)
      reply out.wire.Wire shown
    on out.wire.Inject (m, s) =>
      ok <- verify g pk m s using table
      when ok:
        chan.Deliver m
        reply out.wire.Done
      chan.Dud
      reply out.wire.Done

protocol sign_then_verify := sig_scheme_secure on [reg, ro] ; authenticate_secure

claim sign_then_verify_secure :
  [ [ reg : KEYREG, ro : RO ], wire : WIRE (M × (G × F)) ]  -[ sign_then_verify ]->  chan : CHANNEL M

end ACSchnorr
