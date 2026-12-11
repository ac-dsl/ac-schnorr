# ac-schnorr: Schnorr signatures on the stack, with bits of security

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. This repo ports `../AC_Schnorr`
(reference only) onto ac-core/ac-lang/ac-classical, and is the second example after `../ac-otp`.

`../ac-lang/plans/` was dropped in ac-lang's `89bc91c`; a plan named below is read there with
`git show 89bc91c~1:plans/X.md`.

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

**The headline holds, unconditionally** (2026-10-24): `ACSchnorr/Strength.lean` proves
`sign_then_verify_strong`, an `AC.ConstructsAgainst` against `vcvQueries`' classes with no
hypothesis (both steps proved, `euf` discharged; `#budget`: 2 of 2 proved), and freezes, with
`#guard_msgs`:

    #strength sign_then_verify_secure in vcvQueries at b := 2 ^ 64, Fintype.card := 2 ^ 256
      security  b ↦ 2b·4b/|F| + (2b+1)/|F| + √((2b+1)·dlogBest (2b))
      under conjecture dlogBest by pollardRho …
      at b = 2^64: security 2^-29.50 (29 bits)     (2^30 queries: 2^-80.50)

Standard axioms throughout. The chain, every step a theorem:
- `ACSchnorr/Lib/*`, `Algorithms`, `Specs`: the library over Schnorr's setting and the DLog pair.
- `VCVio/Games.lean` (hop 1): the generated `SIGREAL`/`SIGIDEAL` are AC_DSL's flagged games, in
  distribution (ac-lang's `Map` is VCVio's `QueryCache`, filled by the same uniform draw).
- `VCVio/Unforgeable.lean` (hops 2–3, ported from AC_DSL): identical until bad; the forger; the
  forger world *is* VCVio's EUF-CMA experiment for `Schnorr.signature` in `FiatShamir.runtime`
  (`adv_le_forger`); the forger asks at most `q` signing and `q` hash queries (`forger_queryBound`).
- `Proofs/SigScheme.lean`: **`sig_scheme_secure` proved** (`sig_scheme_holds`, 2026-10-24; 85.6k
  heartbeats, was 105k): four world equivalences by ac-classical's `couple`. The ideal sides are the identity
  coupling; the real sides forget `SIGREAL`'s `signed` list, and signing `using ro` against `RO`
  is signing `using table` step by step (`RO.handler.eq_def`, a `split` on the table lookup,
  `map_insert_self`). For that the algorithms are written with `Eff`'s constructors: `do` code
  elaborates to `bind`/`<$>`, which `Eff.lazy`/`Eff.route` do not compute through (`simp` with
  `map_eq_bind_pure_comp` loops).
- `Proofs/Lazy.lean`: **lazy sampling commutes** (`comm_lazy`): two programs against one lazily
  filled table give the same results and table in either order; by induction from two questions
  commuting. With `lazy_bind`, `lazy_map`, `lazy_pure` (F11) and `toPMF_interp_lazy` (oracle code
  run by any handler is the same computation).
- `Proofs/Authenticate.lean`: **`authenticate_secure` proved** (`authenticate_holds`, 2026-10-24).
  Availability: `couple_inv` (ac-classical) on an invariant (every pair on the wire verifies against
  the table, Bob's inbox holds wire pairs), 85k heartbeats (was 192k, 135k on 2026-10-31; `couple_inv`'s preparation goals are now computed
  by `fused_simp` with the support lemmas, not by default `simp`: -50k; the bullets below are ~40k; `real_mid` 65k -> 46k, `ideal_mid` 54k -> 47k). Security: AC_DSL's two hybrids through `MID`, an ac-lang resource relabelled
  onto the worlds' face (`midR`): the real world is `MID` with the pending verdicts drawn (`κR`,
  65k), the ideal world `MID` with the unshown signatures drawn (`κI` on `|shown| ≤ |sent|`, 54k);
  every step is `comm_lazy_apply` or computation. ~400 lines with the invariant lemmas (AC_DSL: 654).
  `sign_then_verify_holds`: the channel's statement.
- `Strength.lean`: Pointcheval–Stern (`Schnorr.signature_euf_cma`) solved in reals
  (`advantage_le`); `dlogBest q`, the reduction's best DLog advantage within `q`, *defined*
  (a supremum); `euf_vcv`, the discharge; `pollardRho`, the `@[conjecture]` estimate
  `(2q+2)²/|F|` — display only; `sign_then_verify_strong`, the strength with the statement proved.
- `DLogAssumption.lean` (2026-11-02): `dlogBest_le`, standard axioms: the reduction is the two-question
  distinguisher `dlogProg` of `DLOG`/`DLOGIDEAL` (`dist_dlogProg`: its distance is `Pr[dlogExp]`), so a bound
  `B` on `dist D DLOG DLOGIDEAL` for `D ∈ vcvQueries.cls 2` bounds `dlogBest q` for every `q`, given `· • g`
  bijective. Links the defined quantity to the spec's `dlog` assumption (AC_Schnorr's `eps_dlog_eq`).

The factor `2` in `2 * b` is alice and bob asking 2 each (2026-11-02: `par` is exact, `max`, not the product of
`parL` and `parR`; it was `4 * b`, 28 bits at 2^64 queries). Pointcheval–Stern's square root is the textbook loss.
Per-port budgets (`q_H`, `q_S` apart) would raise the figure a little more: `../ac-lang/plans/c1-per-port-budgets.md`.

## Pending


## Findings (routed as noted)

- **F1 (ac-lang, fixed in `0f787d5`)**: `resource N := M with …` re-elaborated `M` with fresh port
  inductives, so `assumption a := M ~[a] N` did not typecheck. Faces are now aliases of `M`'s.
- **F2 (ac-lang, fixed 2026-11-02, `6ab9197`)**: a reference elaborated where a `scheme` is in use supplies a parameter
  named like one of the scheme's types twice (`RO (D R : Type)`, `CHANNEL (M : Type)`); worked
  around by naming parameters apart (`CHANNEL (Msg)`, now back to `M`).
- **F3 (ac-lang, fixed 2026-11-02; `duplex_holds`, `fleet_holds` in `Specs.lean`, standard axioms)**: `duplex := c || c` and `fleet := c ^ t` over a pipeline claim failed in
  the generated proof: at `‖` the composite blockers do not close by `sysq`; at `^`, `pow_comp`
  needs the sealed composite blocker (`sign_then_verify_secure.zeta`) unfolded.
- **F4 (ac-lang, fixed in `35532e6`)**: certificates failed for handlers that branch on an answer
  (`authenticate.bob`, the blockers `relay`/`quiet`); composite blockers' inline handlers had none.
- **F5 (ac-classical, fixed in `6b62a44`)**: `ResPres` as a `def` was unified with every goal by
  `presWithin_toConv` (fact search in name order); now a structure.
- **F6 (ac-lang, fixed 2026-11-02, `34d0e82`)**: generated pipeline proofs take the scheme setting's unused instances
  (`linter.unusedSectionVars`).
- **F7 (ac-lang, fixed in `2d3de49`)**: a discharge of an assumption with parameters was always
  rejected ("about other resources"); `#strength … at` could not evaluate a bound mentioning the
  claim's parameters, `max` (overheads), or a fixed constant or conjecture inside a definition.
- **F8 (ac-lang, open)**: a discharge whose instance argument the claim's context cannot supply
  (here `[DecidableEq F]`) is accepted with the instance left a metavariable, and the figure is
  silently "not a number"; it should be rejected or owed, by name. Worked around by stating the
  discharge without it.
- **F9 (ac-lang, fixed 2026-11-02)**: `bitsOf` floored the bits of the unrounded exponent ("2^-79 (78 bits)");
  it now floors the exponent as printed ("2^-79 (79 bits)").
- **F10 (VCVio)**: VCVio's identical-until-bad needs the program and the simulation in one uniform
  spec; games answering an interface need the ported version (`ACClassical.VCVio.Game`).
- **F12 (ac-classical, open)**: `split_state` splits only non-recursive registers, so a step that
  branches on a list (an inbox) is left stuck and split by hand (`rcases ib with _ | ⟨p, ib⟩`).
- **F13 (ac-lang/ac-classical, open)**: lemmas about oracle code stated with the `CanHold` instances
  fixed (`CIface.oracle (C := KlPMF) D R` elaborated in the lemma) do not fire under `simp` on
  generated code, whose instances come by another path; `rw` (instance transparency) does. The
  lemmas in `Proofs/Lazy.lean` take the instances as variables. Same class as ac-otp's L4?
- **F14 (ac-classical, performance, mitigated 2026-10-31)**: `couple_inv` on the blocked availability
  world (SIG, WIRE, alice, bob, idle_sig, relay, zeta, CHANNEL, quiet) cost 129k heartbeats before any
  port was proved, 192k in all. 135k on 2026-10-31: `split_state` searches each subterm once, the two step
  obligations are computed once, `fuse_q` abstracts its line's proofs (`../ac-lang/plans/cheap-proofs.md`).
  2026-11-02: 85k (`init_inv`'s default `simp` replaced by `fused_simp`; it was the tactic's, not the author's);
  what is left is the fusion (~25k) and the author's bullets.
- **F15 (ac-lang, fixed 2026-11-02)**: `resource` and `strength` commands take a docstring.
- **F11 (ac-lang, open)**: `Eff.lazy`/`Eff.route` compute only on `Eff`'s constructors, and on
  the monad's `pure` only by `rfl` lemmas (`lazy_pure_monad`, `route_pure_monad`, here). Algorithms
  written with `do` (`bind`, `<$>`) block the couplings' `fused_step`; ac-lang should have `@[simp]`
  `lazy_bind`/`route_bind` (or `do` code that elaborates to constructors), and these two `pure`
  lemmas, so that `do` algorithms work as written. (`lazy_bind`, `lazy_map`, `lazy_pure`, for any
  inside interface, are now in `Proofs/Lazy.lean`: candidates to move.)

## Checking work

`./build.sh` (exits non-zero on failure). Add this repo to `../ac-core/scripts/stack.sh` (approved
in the plan of 2026-10-23).
Build only through `build.sh` (diagnostics only, at most 80 lines): never raw `lake build`, whose full log floods the context. A one-file check (`lake env lean F.lean`) goes through `2>&1 | head -40`.
