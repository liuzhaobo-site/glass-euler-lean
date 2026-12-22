# Verification

The toolchain is Lean 4.35.0. The root manifest fixes mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679` and records eight additional packages. Do not update the lockfile when reproducing this release.

Run the commands in [README.md](README.md) from a fresh checkout. An existing installation with the exact external packages and their compiled libraries may skip the cache download. The script builds the local project with Lake. On an existing checkout Lake may reuse up-to-date objects.

## Checks

* The verifier inventories 1,837 original modules, ten additional proof modules and the combined entry point. The source scan is a preliminary check.
* [Statements.lean](verification/Statements.lean) prints definitions, types, proof terms and 39 explicit axiom reports, including both main declarations and the public projections.
* [Trace.lean](verification/Trace.lean) imports only the reconstruction and a Lean utility. It rejects imports of Submission12, EuclideanPaper12 and BackReady12. The verifier checks the dependencies of the reconstructed result against the combined environment.
* [Audit.lean](verification/Audit.lean) checks the module inventory, compares imported declaration data with the environment, collects transitive axioms and records local references in types and values. The allowlist is `propext`, `Classical.choice` and `Quot.sound`.
* [Replay.lean](verification/Replay.lean) reads local objects and replays the union of their declarations over an environment containing external imports only. The driver uses Lean runtime operations outside the proof library. Compiler-generated unsafe recursive implementations are reported separately. The verifier rejects any of the 39 inspected theorems that depends on a skipped implementation.

A successful run exits with code zero and ends with a PASS summary. Inspect `.verification/commands.json`, `.verification/summary.json` and the build, Statements, Trace, Audit and Replay logs. The verifier also records source and object hashes. Logs and build products are ignored by Git.

The trust base includes the pinned Lean distribution and external packages. Kernel replay checks formal proof terms. Correspondence between mathematical prose and formal definitions requires separate review. Earlier conditional lemmas may remain in the library. The original and reconstructed final statements have no additional hypothesis supplying the desired estimates.
