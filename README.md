# Glass–Euler | Lean 4 formalization

Companion to **Exact boundary controllability of the one-dimensional full Euler equations in Lagrangian coordinates**, by Feizheng Huang, Zhaobo Liu and Yuesheng Zhuo.

This repository combines the original Lean development with a reconstruction of the coupling argument and additional checks for the 21-page manuscript. It contains source code and verification tools. The manuscript is distributed separately.

## Build and verify

Install Git, Python 3.9 or newer and [elan](https://github.com/leanprover/elan). Open the repository root. Use the pinned Lean toolchain and the committed Lake manifest.

```sh
lake exe cache get
python3 -X utf8 verification/verify.py
```

The first command downloads the external mathlib cache. The second builds the full local library, checks dependency revisions and axiom usage, traces the reconstructed proof, then replays the local declarations through the Lean kernel. On macOS and Linux, `./check.sh` runs the same verifier. For compilation alone, run `lake build GlassEuler`.

For a clean reproduction start with a fresh checkout. Allow time and disk space for the external dependencies and the 1,848 local modules. See [Verification](VERIFICATION.md) for logs, trust assumptions and the meaning of a pass.

## Main results

Import the public entry point in Lean.

```lean
import GlassEuler

#check Glass.Euler21.theorem_1_1
#check Glass.Euler21.theorem_1_2
#check Glass.Euler21.proposition_2_1
#print axioms Glass.Green12.rebuilt_main
```

| Manuscript | Public declaration | Target |
| --- | --- | --- |
| Theorem 1.1 | `Glass.Euler21.theorem_1_1` | `Glass.GlobalTarget` |
| Theorem 1.2 | `Glass.Euler21.theorem_1_2` | `Glass.UniformLocalTarget12` |
| Proposition 2.1 | `Glass.Euler21.proposition_2_1` | `Glass.TerminationTarget` |

[GlassEuler.lean](GlassEuler.lean) exposes the three projections of the reconstructed proof. Both [the original assembly](Submission12.lean) and [the reconstruction](Recheck/Join.lean) prove the same conjunction. They share lower-level results. The reconstruction does not import the original final theorem.

The filenames and some comments in the original modules retain the numbering of an earlier manuscript. [Proof guide](PROOFS.md) maps the current numbering and explains differences in the proofs.

## Source and attribution

The original development consists of the root modules collected by [Glass12.lean](Glass12.lean) and the `Paper/` and `Next/` trees. The `Recheck/` directory contains ten additional mathematical modules. The `verification/` directory contains review tools, separate from the proof library.

See [third-party notices](THIRD_PARTY.md) for the five imported fixed-point modules and their MIT license. No project-wide license is specified by this distribution.
