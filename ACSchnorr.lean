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
-/
import ACSchnorr.Specs
import ACSchnorr.VCVio.Games
