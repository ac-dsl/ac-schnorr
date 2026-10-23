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

- `ACSchnorr/Lib/*`, `ACSchnorr/Algorithms.lean`, `ACSchnorr/Specs.lean`: the library and the DLog
  pair, elaborated; `sign_then_verify_secure`'s pipeline builds. `#strength … in vcvQueries` owes
  only the bound on `euf` (overhead `4 * b`).
- `ACSchnorr/VCVio/RandomOracle.lean`, `ACSchnorr/VCVio/Unforgeable.lean`: AC_DSL's
  unforgeability argument, ported: the flagged games over `SIGREAL`'s interface, identical until
  bad, the forger, and `adv_le_forger` (the flagged games' advantage is at most the forger's
  EUF-CMA advantage for VCVio's `Schnorr.signature` in `FiatShamir.runtime`).

## Pending

- Hop 1: the generated `SIGREAL`/`SIGIDEAL` are the flagged games in distribution.
- The forger's query bounds; Pointcheval–Stern (`Schnorr.signature_euf_cma`); the discharge of `euf`
  in `vcvQueries`; the conjecture; the frozen `#strength` with bits.
- Proofs of the claims themselves (`sig_scheme_secure`, `authenticate_secure`).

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

## Checking work

`./build.sh` (exits non-zero on failure). Add this repo to `../ac-core/scripts/stack.sh` (approved
in the plan of 2026-10-23).
