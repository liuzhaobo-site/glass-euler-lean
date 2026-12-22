import ScaleExist12
import SharpFrame12

/-! The comparison of arbitrary small Euler histories. No alignment of
the two meshes, parametrization of their events or prescribed vanishing
cutoff sequence enters this result. -/
namespace Glass.Evolution12
open MixedGrid12
theorem small_comparison {γ : ℝ} (hg : 1 < γ) : SmallComparison γ :=
  comparison_of_sharp hg (fun _ hk => sharp_frame hg hk)
end Glass.Evolution12


