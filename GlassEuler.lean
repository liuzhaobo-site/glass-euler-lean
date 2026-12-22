import Glass12
import Recheck.Bridges
import Recheck.Clip
import Recheck.Crossing
import Recheck.Entropy
import Recheck.Family
import Recheck.Feasible
import Recheck.Instances
import Recheck.Join
import Recheck.Residual
import Recheck.Weights

/-! Combined entry point for the original project and the reconstructed proof.
The numbering below follows the 21-page manuscript. -/

namespace Glass.Euler21

theorem proposition_2_1 : TerminationTarget :=
  Green12.rebuilt_main.1

theorem theorem_1_1 : GlobalTarget :=
  Green12.rebuilt_main.2.2

theorem theorem_1_2 : UniformLocalTarget12 :=
  Green12.rebuilt_main.2.1

end Glass.Euler21
