/-
# ac-schnorr: Schnorr signatures, with bits of security

| Module | Contents |
|---|---|
| `ACSchnorr.Lib.Signature` | signatures: keys, a random oracle, the ideal service, the unforgeability games |
| `ACSchnorr.Lib.Channel` | wires and authenticated channels |
| `ACSchnorr.Lib.SignThenVerify` | a scheme builds ideal signatures; ideal signatures and a wire build a channel |
| `ACSchnorr.Algorithms` | Schnorr's key generation, signing and verification, as classical code |
| `ACSchnorr.Specs` | the discrete logarithm as an assumption |
| `ACSchnorr.VCVio.RandomOracle` | the random oracle's table: it only grows, and fixes what it has answered |
| `ACSchnorr.VCVio.Unforgeable` | telling `SIGREAL` from `SIGIDEAL` is forging Schnorr in VCVio's EUF-CMA experiment |
| `ACSchnorr.VCVio.Games` | the generated `SIGREAL`, `SIGIDEAL` are the flagged games, in distribution |
| `ACSchnorr.Proofs.Lazy` | lazy sampling commutes: two programs against one lazily filled table, in either order |
| `ACSchnorr.Proofs.SigScheme` | `sig_scheme_secure`, proved: Schnorr's scheme builds ideal signatures, up to `euf` |
| `ACSchnorr.Proofs.Authenticate` | `authenticate_secure`, proved: ideal signatures and a wire build the channel, exactly |
| `ACSchnorr.DLogAssumption` | `dlogBest` is bounded by the specification's `dlog` assumption: the reduction is a two-question distinguisher |
| `ACSchnorr.Strength` | `euf` discharged in `vcvQueries` (Pointcheval–Stern); the channel in bits, under the Pollard-rho conjecture |
-/
import ACSchnorr.Specs
import ACSchnorr.Proofs.Authenticate
import ACSchnorr.Strength
import ACSchnorr.DLogAssumption
