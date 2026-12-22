import PressureRadon12
import LocalGain12

namespace Glass.EntropyLocal12

/-- Both inequalities of (3.10), including the comparison of the
finite Radon measures on all Borel sets of the strip. -/
theorem radon_gain {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    RadonGain γ p := radon_of_local hg hp (local_gain hg hp)

end Glass.EntropyLocal12
