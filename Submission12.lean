import EuclideanPaper12
import SmallComparison12
import BackReady12

/-! Main results of `Glass_Euler_Submission.pdf` (12-page version).
The two components are constructed from the Euler front histories and
reverse weighted transport trials respectively. -/
namespace Glass.Submission12

theorem all_main : TerminationTarget ∧ UniformLocalTarget12 ∧ GlobalTarget :=
  Green12.all_of_scaled_trials (Green12.euclidean_scaled_from_components
    (fun _ hg => Evolution12.small_comparison hg)
    (fun _ hg => Reverse12.Weighted.RateMap.back_family hg le_rfl))

/-- Proposition 2.1 (exact termination). -/
theorem proposition_2_1 : TerminationTarget := all_main.1

/-- Theorem 2.1 (control to a prescribed state of higher entropy). -/
theorem theorem_2_1 : GlobalTarget := all_main.2.2

/-- Theorem 2.2 (local control time, uniform on compact reference sets). -/
theorem theorem_2_2 : UniformLocalTarget12 := all_main.2.1

end Glass.Submission12

