import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter
open scoped Topology
namespace Glass.Tilt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E}

/-- A compactly supported extension agreeing locally even at boundary points of K. -/
theorem cutoff_extend_near (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  have ho : IsOpen {x | ContDiffAt ℝ 1 f x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (show ContDiffAt ℝ 1 f x from hx).eventually (by simp)
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK ho (fun x hx => hf x hx)
  obtain ⟨V,hV,hLV,hVU⟩ := exists_compact_between hL ho hLU
  obtain ⟨φ,hφ,_,hs,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hL.isClosed hLV
  have hsub : tsupport (φ • f) ⊆ V := by
    refine (tsupport_smul_subset_left φ f).trans ?_
    rw [tsupport, hs]
    exact closure_minimal interior_subset hV.isClosed
  refine ⟨φ • f, contDiff_iff_contDiffAt.mpr ?_,
    hV.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  · intro x
    by_cases hx : x ∈ V
    · exact hφ.contDiffAt.smul (show ContDiffAt ℝ 1 f x from hVU hx)
    · have hz : x ∉ tsupport (φ • f) := fun hx' => hx (hsub hx')
      exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hz)
  · intro x hx
    filter_upwards [isOpen_interior.mem_nhds (hKL hx)] with y hy
    rw [Pi.smul_apply', (he y).mp (interior_subset hy), one_smul]

theorem cutoff_extend (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ EqOn g f K := by
  obtain ⟨g,hg,hc,he⟩ := cutoff_extend_near hK hf
  exact ⟨g,hg,hc,fun x hx => (he x hx).eq_of_nhds⟩

end Glass.Tilt
