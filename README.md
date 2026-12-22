# ac-schnorr

**Schnorr signatures** in the AC DSL, with **bits of security**: Schnorr's scheme builds an ideal
signing service, ideal signatures and an insecure wire build an authenticated channel, and the
composite's error is bounded, in VCVio's query model, by explicit terms and the best discrete-log
advantage of the Pointcheval–Stern reduction. The second example of the stack, after
[`ac-otp`](../ac-otp): a computational one.

**Status: v0.1.0, done.** The headline theorem has no hypothesis; standard axioms only; no `sorry`.

## The example

The protocol, two steps composed (`ACSchnorr/Lib/SignThenVerify.lean`):

```lean
protocol authenticate where
  assumes sig  : SIG                        -- ideal signatures
  assumes wire : WIRE (M × (G × F))         -- Eve reads everything, and decides what Bob gets
  builds  chan : CHANNEL M                  -- Bob gets only what Alice sent
  converter alice at A :=
    on out.Send m =>
      s <- sig.Sign m
      wire.Put (m, s)
      reply out.Sent
  converter bob at B := ...                 -- take a pair off the wire; keep it if it verifies

protocol sign_then_verify := sig_scheme_secure on [reg, ro] ; authenticate_secure

claim sign_then_verify_secure :
  [ [ reg : KEYREG, ro : RO ], wire : WIRE (M × (G × F)) ]  -[ sign_then_verify ]->  chan : CHANNEL M
```

and what Lean prints about it (`ACSchnorr/Strength.lean`, frozen by `#guard_msgs`):

```
#strength sign_then_verify_secure in vcvQueries at b := 2 ^ 64, Fintype.card := 2 ^ 256

security  b ↦ 2b·4b/|F| + (2b+1)/|F| + √((2b+1)·dlogBest (2b))
under conjecture dlogBest by pollardRho: the best attack known, not a theorem
at b = 2^64, |F| = 2^256: security 2^-29.50 (29 bits)      (at b = 2^30: 2^-80.50, 80 bits)
```

`dlogBest` is a *defined* quantity, never assumed small: VCVio charges for queries only, so no true
numeric bound on discrete log exists in this model. Pollard's rho, declared with `@[conjecture]`,
enters only the displayed number. See [`ac-classical`](../ac-classical)'s README, *What the cost
model cannot say*.

## Where to read

| | Files |
|---|---|
| **Specification** | `Lib/Signature.lean` (keys, random oracle, `SIG`, the games), `Lib/Channel.lean` (re-exports `ACStd.{WIRE, CHANNEL}`), `Lib/SignThenVerify.lean` (the protocols and claims), `Algorithms.lean` (Schnorr's code), `Specs.lean` (the DLog assumption; the channel twice and `t` times) |
| **Proofs** | `Proofs/SigScheme.lean` (`sig_scheme_holds`), `Proofs/Authenticate.lean` (`authenticate_holds`), `Proofs/Lazy.lean` (lazy sampling commutes) |
| **The computational bound** | `VCVio/Games.lean`, `VCVio/Unforgeable.lean` (forging is VCVio's EUF-CMA), `DLogAssumption.lean`, `Strength.lean` (`sign_then_verify_strong`, the headline) |

All under `ACSchnorr/`; `ACSchnorr.lean` has the module map.

## Building

```
./build.sh        # fetches Mathlib's cache on first run, shows only diagnostics
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first so Lake does not compile Mathlib from source.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).
