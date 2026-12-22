# Proof guide

The reference manuscript is the 21-page English version. Its TeX source has SHA-256
`ab901752df42c8a158b7e754ed412c73e611f6392db247b498bc5d2efd7dae7e`.

## Targets and numbering

| Current result | Original declaration under `Glass.Submission12` | Scope |
| --- | --- | --- |
| Theorem 1.1 | `theorem_2_1` | For every exponent greater than one, a prescribed constant of strictly higher entropy can be reached at a common time for all sufficiently close initial data, with arbitrarily small spatial variation. |
| Theorem 1.2 | `theorem_2_2` | Uniform local time estimates on compact sets, free and prescribed targets, the entropy criterion for distinct constant states, attainment of the minima and failure of a universal time for all nearby ordered pairs. |
| Proposition 2.1 | `proposition_2_1` | Exact termination with the prescribed smallness, time and entropy bounds. Here the time and terminal state may depend on the datum. |

The entropy solution and spatial budget are defined in [Euler.lean](Paper/Defs/Euler.lean). The target definitions are in [Main.lean](Paper/Main.lean) and [Main12.lean](Main12.lean). The spatial BV bound is uniform in time. Time continuity is in the L1 metric. Boundary traces are free. No additional strong measurability in the BV norm is claimed.

## Reconstruction

The original entry is `Glass.Submission12.all_main`. The second entry is `Glass.Green12.rebuilt_main`. Both have type
`Glass.TerminationTarget ∧ Glass.UniformLocalTarget12 ∧ Glass.GlobalTarget`.

1. [Family](Recheck/Family.lean) constructs a common compact convex domain and a continuous reverse update for admissible parameters, verifies its fixed-point outputs and connects finite grids to the limit. It reuses the transport and interaction estimates.
2. [Clip](Recheck/Clip.lean) extends the input to the entire trial domain. For positive budget a and nonnegative homogeneous cost q, the map sends u to a u / max(a,q(u)). It is continuous and equals the identity on affordable inputs.
3. [Join](Recheck/Join.lean) combines this family with the forward estimates on one product domain. At matching markers the five-pass budget restores the original input. The argument then uses the grid limit, matching and scaling lemmas to obtain all three targets.

## Additional checks

| File | Manuscript connection |
| --- | --- |
| [Entropy](Recheck/Entropy.lean) | Lemma 2.1, including the physical entropy criterion and local bounds |
| [Weights](Recheck/Weights.lean) | Section 4, compact weight domain, Euclidean encoding and drop between means |
| [Crossing](Recheck/Crossing.lean) | Equations (5.18) and (5.26), including the time of full support crossing |
| [Bridges](Recheck/Bridges.lean) | Normalization, projection, row solution, waiting convention and absorption |
| [Residual](Recheck/Residual.lean) | Projection loss and the weighted matrix identity |
| [Instances](Recheck/Instances.lean), [Feasible](Recheck/Feasible.lean) | Feasible positive parameters and examples, including distinct equal-entropy states |

The two proofs reuse front comparison, separation, weighted estimates, compactness and other parts of the same library. Only Family, Clip and Join among the added modules are needed by the reconstructed main proof. The remaining modules supply separate checks. In particular, the reconstructed proof uses the operator-norm construction. A separate Frobenius projection calculation does not identify the two nonlinear updates pointwise. The formal development establishes the displayed targets without claiming a line-by-line transcription of every auxiliary argument in the manuscript.
