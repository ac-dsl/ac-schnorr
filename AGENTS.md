# ac-schnorr: Schnorr signatures on the stack, with bits of security

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. This repo ports `../AC_Schnorr`
(reference only) onto ac-core/ac-lang/ac-classical, and is the second example after `../ac-otp`.

## Goal

`#strength sign_then_verify_secure in vcvQueries at …` shows **bits of security** in the infoview,
from theorems: the channel's error is bounded, against distinguishers written in VCVio asking at most
`q` questions, by explicit query terms plus the best DLog advantage of Schnorr's Pointcheval–Stern
reduction (a *defined* quantity); an estimate of that quantity (the best attack known) is declared
with ac-lang's `@[conjecture]` and enters only the display.

## Decisions (user, 2026-10-23; do not relitigate)

- **Honest bits.** VCVio charges only for queries, so pure Lean code is free and a DLog
  distinguisher wins with two queries: a numeric bound `< 1` on `dlog` (or on `euf` without a
  reduction) is *false* in the model and is never stated or assumed. Bounds are reductions' bounds;
  numbers come from a declared estimate, labelled in the output.
- **The spec library** (keys, oracle, signatures, wire, channel, the two steps) lives here until a
  second example needs it. It is written over Schnorr's setting, not an abstract `scheme`: a
  computational bound is about one scheme, and `#strength` matches a discharge against the claim's
  own resources (a reference only applies section variables, by name).
- **Cost model**: ac-classical's `vcvQueries` (total non-coin queries).

## State

**The headline holds** (2026-10-24): `ACSchnorr/Strength.lean` declares
`sign_then_verify_secure.strength` (an `AC.ConstructsAgainst` against `vcvQueries`' classes; the two
steps' claims are its hypotheses until proved) and freezes, with `#guard_msgs`:

    #strength sign_then_verify_secure in vcvQueries at b := 2 ^ 64, Fintype.card := 2 ^ 256
      security  b ↦ 4b·8b/|F| + (4b+1)/|F| + √((4b+1)·dlogBest (4b))
      under conjecture dlogBest by pollardRho …
      at b = 2^64: security 2^-28 (28 bits)        (2^30 queries: 2^-79)

Standard axioms throughout. The chain, every step a theorem:
- `ACSchnorr/Lib/*`, `Algorithms`, `Specs`: the library over Schnorr's setting and the DLog pair.
- `VCVio/Games.lean` (hop 1): the generated `SIGREAL`/`SIGIDEAL` are AC_DSL's flagged games, in
  distribution (ac-lang's `Map` is VCVio's `QueryCache`, filled by the same uniform draw).
- `VCVio/Unforgeable.lean` (hops 2–3, ported from AC_DSL): identical until bad; the forger; the
  forger world *is* VCVio's EUF-CMA experiment for `Schnorr.signature` in `FiatShamir.runtime`
  (`adv_le_forger`); the forger asks at most `q` signing and `q` hash queries (`forger_queryBound`).
- `Proofs/SigScheme.lean`: **`sig_scheme_secure` proved** (`sig_scheme_holds`, 2026-10-24; 105k
  heartbeats): four world equivalences by ac-classical's `couple`. The ideal sides are the identity
  coupling; the real sides forget `SIGREAL`'s `signed` list, and signing `using ro` against `RO`
  is signing `using table` step by step (`RO.handler.eq_def`, a `split` on the table lookup,
  `map_insert_self`). For that the algorithms are written with `Eff`'s constructors: `do` code
  elaborates to `bind`/`<$>`, which `Eff.lazy`/`Eff.route` do not compute through (`simp` with
  `map_eq_bind_pure_comp` loops). `sign_then_verify_of_authenticate`: the channel from the second
  step alone.
- `Strength.lean`: Pointcheval–Stern (`Schnorr.signature_euf_cma`) solved in reals
  (`advantage_le`); `dlogBest q`, the reduction's best DLog advantage within `q`, *defined*
  (a supremum); `euf_vcv`, the discharge; `pollardRho`, the `@[conjecture]` estimate
  `(2q+2)²/|F|` — display only.

The factor `4` in `4 * b` is ac-lang's coarse `par` overhead (alice and bob ask 2 each; `par`
multiplies), and Pointcheval–Stern's square root is the textbook loss: both are why 2^64 queries
leave 28 bits. Tightening either (per-port budgets; a tighter `par` overhead) raises the figure.

## Pending

- **`authenticate_secure`** (error 0), the second step: until proved, a hypothesis of
  `sign_then_verify_secure.strength` (`#budget`, frozen in `Strength.lean`: 1 of 2 proved). It is a
  coupling up to an invariant, not a deterministic one: `sim` signs eagerly (when the wire is read)
  what the real world signed when it was sent, with its own keys and table, so `sim`'s `shown` list
  is the wire's contents and its keys and table are `SIG`'s — the draws of the two signings must be
  matched in the coupling (lazy sampling), as AC_DSL's `Authenticate.lean` (654 lines). `couple κ up
  to ν` (ac-classical) is the tool; the invariant is the work.
- `dlogBest` against the spec's own `dlog` assumption (`eps_dlog` at the reduction's distinguisher,
  as AC_Schnorr's `eps_dlog_eq`): it is defined from VCVio's `dlogExp`, equivalent but not linked.
- `duplex`, `fleet` (F3).

## Findings (routed as noted)

- **F1 (ac-lang, fixed in `0f787d5`)**: `resource N := M with …` re-elaborated `M` with fresh port
  inductives, so `assumption a := M ~[a] N` did not typecheck. Faces are now aliases of `M`'s.
- **F2 (ac-lang, open)**: a reference elaborated where a `scheme` is in use supplies a parameter
  named like one of the scheme's types twice (`RO (D R : Type)`, `CHANNEL (M : Type)`); worked
  around by naming parameters apart.
- **F3 (ac-lang, open)**: `duplex := c || c` and `fleet := c ^ t` over a pipeline claim fail in
  the generated proof: at `‖` the composite blockers do not close by `sysq`; at `^`, `pow_comp`
  needs the sealed composite blocker (`sign_then_verify_secure.zeta`) unfolded.
- **F4 (ac-lang, fixed in `35532e6`)**: certificates failed for handlers that branch on an answer
  (`authenticate.bob`, the blockers `relay`/`quiet`); composite blockers' inline handlers had none.
- **F5 (ac-classical, fixed in `6b62a44`)**: `ResPres` as a `def` was unified with every goal by
  `presWithin_toConv` (fact search in name order); now a structure.
- **F6 (ac-lang, open)**: generated pipeline proofs take the scheme setting's unused instances
  (`linter.unusedSectionVars`).
- **F7 (ac-lang, fixed in `2d3de49`)**: a discharge of an assumption with parameters was always
  rejected ("about other resources"); `#strength … at` could not evaluate a bound mentioning the
  claim's parameters, `max` (overheads), or a fixed constant or conjecture inside a definition.
- **F8 (ac-lang, open)**: a discharge whose instance argument the claim's context cannot supply
  (here `[DecidableEq F]`) is accepted with the instance left a metavariable, and the figure is
  silently "not a number"; it should be rejected or owed, by name. Worked around by stating the
  discharge without it.
- **F9 (ac-lang, open, cosmetic)**: `bitsOf` rounds the exponent but floors the bits:
  "2^-79 (78 bits)" for 2^-78.99.
- **F10 (VCVio)**: VCVio's identical-until-bad needs the program and the simulation in one uniform
  spec; games answering an interface need the ported version (`ACClassical.VCVio.Game`).
- **F11 (ac-lang, open)**: `Eff.lazy`/`Eff.route` compute only on `Eff`'s constructors, and on
  the monad's `pure` only by `rfl` lemmas (`lazy_pure_monad`, `route_pure_monad`, here). Algorithms
  written with `do` (`bind`, `<$>`) block the couplings' `fused_step`; ac-lang should have `@[simp]`
  `lazy_bind`/`route_bind` (or `do` code that elaborates to constructors), and these two `pure`
  lemmas, so that `do` algorithms work as written.

## Checking work

`./build.sh` (exits non-zero on failure). Add this repo to `../ac-core/scripts/stack.sh` (approved
in the plan of 2026-10-23).
