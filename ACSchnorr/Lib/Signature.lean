/-
# Signatures, Schnorr's

Registered keys (`KEYREG`), a random oracle (`RO`), the ideal signing service (`SIG`), and the
unforgeability games (`SIGREAL`, `SIGIDEAL`), whose distance is the assumption `euf`. Ported from
AC_DSL's library (`AcDsl/Examples/Specs`), which wrote them over an abstract `scheme Signature`;
here they are written over Schnorr's algorithms (`ACSchnorr.Algorithms`): public keys are group
elements, secret keys scalars, signatures `G × F`, the hash from `M × G` to `F`. A computational
bound is about one scheme, so the resources are that scheme's: `#strength` matches a discharge of
`euf` against them (`ACSchnorr.Strength`).
-/
import ACSchnorr.Algorithms

open AcSpec

noncomputable section

namespace ACSchnorr

model ACClassical.KlPMF

variable (F G M : Type) [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
  [DecidableEq G] [DecidableEq M] (g : G)

resource KEYREG where
  -- Alice holds a registered key pair; Bob and Eve know her public key.
  interface A : KeyPair => Pair (G × F)
  interface B : PublicKey => Key G
  interface E : PublicKey => Key G
  state (pk, sk) : G × F <-$ keygen g
  rule pair:             on A.KeyPair do reply A.Pair (pk, sk)
  rule pk (i in {B, E}): on i.PublicKey do reply i.Key pk

-- Nobody attacking: nobody reads the public key.
blocking idle_keys for E of KEYREG := skip

resource RO where
  -- A random oracle: a fresh uniform answer the first time a point is asked, the same every time
  -- after; Alice, Bob and Eve each have a port.
  interface A : Hash (M × G) => Value F
  interface B : Hash (M × G) => Value F
  interface E : Hash (M × G) => Value F
  state table : Map (M × G) F := empty
  rule hash (i in {A, B, E}):
    on i.Hash x
    do when x not in table: table[x] <-$ uniform F
       reply i.Value table[x]

-- Nobody attacking: nobody asks the oracle anything.
blocking idle_oracle for E of RO := skip

resource SIG where
  -- An ideal signing service. Alice signs messages; anyone verifying a pair is told it is valid
  -- only if the signature checks out and Alice signed that message. Eve knows the public key and
  -- can evaluate the hash the signatures are made with; she cannot make valid a pair that Alice
  -- did not sign.
  interface A : Sign M => Signature (G × F)
  interface B : Verify (M × (G × F)) => Verdict Bool
  interface E
    PublicKey => Key G
    Hash (M × G) => Value F
  state (pk, sk) : G × F <-$ keygen g
  state signed   : List M  := []
  state table    : Map (M × G) F := empty
  rule sign:
    on A.Sign m
    do s <- sign g pk sk m using table
       signed := signed push m
       reply A.Signature s
  rule verify:
    on B.Verify (m, s)
    do ok <- verify g pk m s using table
       reply B.Verdict (ok and m in signed)
  rule key: on E.PublicKey do reply E.Key pk
  rule hash:
    on E.Hash x
    do when x not in table: table[x] <-$ uniform F
       reply E.Value table[x]

-- Nobody attacking: nobody reads the public key or evaluates the hash.
blocking idle_sig for E of SIG := skip

resource SIGREAL where
  -- The unforgeability game in the random-oracle model: the public key, a signing oracle, a
  -- validity check, and the hash.
  interface A
    PublicKey     => Key G
    Sign M        => Signature (G × F)
    Valid (M × (G × F)) => Verdict Bool
    Hash (M × G)  => Value F
  state (pk, sk) : G × F <-$ keygen g
  state signed   : List M  := []
  state table    : Map (M × G) F := empty
  rule key:   on A.PublicKey do reply A.Key pk
  rule sign:
    on A.Sign m
    do s <- sign g pk sk m using table
       signed := signed push m
       reply A.Signature s
  rule valid:
    on A.Valid (m, s)
    do ok <- verify g pk m s using table
       reply A.Verdict ok
  rule hash:
    on A.Hash x
    do when x not in table: table[x] <-$ uniform F
       reply A.Value table[x]

resource SIGIDEAL := SIGREAL with
  rule valid:
    on A.Valid (m, s)
    do ok <- verify g pk m s using table
       reply A.Verdict (ok and m in signed)      -- never accepts what it did not sign

-- Telling the games apart is forging (`ACSchnorr.Unforgeable`).
assumption euf : eps := SIGREAL ~[eps] SIGIDEAL

end ACSchnorr
