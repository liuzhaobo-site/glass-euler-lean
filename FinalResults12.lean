import Submission12
import BoundaryTargets12
import CompactLiu12
import EqualShock12
import LocalFlow12
import WidthFlow12

namespace Glass.Submission12

/-- Theorem 2.1 with explicit measurable interior boundary controls and
strong initial and terminal traces on the same trajectory. -/
theorem theorem_2_1_with_controls : Boundary12.ExplicitGlobal :=
  Boundary12.global_iff_controls.mp theorem_2_1

/-- The paper's equal-strength shock construction gives the local and
global conclusions from the exact termination proposition. -/
theorem theorems_via_equal_shocks : UniformLocalTarget12 ∧ GlobalTarget :=
  EqualShock12.reduction proposition_2_1

end Glass.Submission12

