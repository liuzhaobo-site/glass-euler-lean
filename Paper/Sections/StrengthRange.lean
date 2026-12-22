import Paper.Sections.BookEquations

/-! A single choice of a small mass works for all finite sets of labels
and for all positive thicknesses of the probability shapes. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

structure StrengthRange (γ H h B δ V : ℝ) (p : State) : Prop where
  columns : UniformColumns γ H V p
  fields : 2*V ≤ δ
  jumps : 2*V ≤ 1/2
  spend : 24*spendCoeff h B*V < 1
  mass : exp (8*(2*B/h)*V) ≤ 2
  absorb : 288*B*V ≤ 1/2

theorem strength_range (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ)
    (h B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ V ∈ Icc (0:ℝ) η, StrengthRange γ H h B δ V p := by
  obtain ⟨c,hc,hu⟩ := uniform_columns hg hp hH
  have sm (k r : ℝ) (hr : 0 < r) : ∀ᶠ V in 𝓝 (0:ℝ), k*V < r :=
    (show Continuous (fun V : ℝ => k*V) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hr))
  have he : ∀ᶠ V in 𝓝 (0:ℝ), exp (8*(2*B/h)*V) < 2 :=
    (show Continuous (fun V : ℝ => exp (8*(2*B/h)*V)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨s,hs,hs'⟩ := nhds_basis_closedBall.mem_iff.mp ((sm 2 _ hδ).and
    ((sm 2 (1/2) (by norm_num)).and ((sm (24*spendCoeff h B) 1 one_pos).and
      (he.and (sm (288*B) (1/2) (by norm_num))))))
  refine ⟨min s c,lt_min hs hc,?_⟩
  intro V hv
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp hv.2
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs' (show V ∈ closedBall (0:ℝ) s by
    rwa [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hv.1])
  exact ⟨hu V ⟨hv.1,hv₂⟩,h₁.le,h₂.le,h₃,h₄.le,h₅.le⟩

end Glass
