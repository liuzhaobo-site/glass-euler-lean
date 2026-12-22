import Completion12

/-! Closedness and determination by the dense approximating data.
Only convergence of the start slice and the errors is used. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12

theorem domain_closed (γ X H : ℝ) (K : Set Point) (r : ℝ) :
    IsClosed {f | Domain γ X H K r f} := by
  apply isClosed_of_closure_subset
  intro f hf
  have he (n : ℕ) : ∃ (U : Path) (u δ B : ℝ),
      Actual γ X H δ B K U ∧ 0 ≤ u ∧ u+r ≤ 8 ∧ dist (δ+B) 0 ≤ mesh n ∧
      dist (data γ (U u)) f ≤ mesh n ∧ 0 ≤ r := by
    have hd := half_pos (Row.portion n).1
    obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hf _ hd
    change Domain γ X H K r g at hg
    obtain ⟨a⟩ := hg.2
    obtain ⟨i,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp a.err _ (Row.portion n).1).and
      (Metric.tendsto_nhds.mp a.initial _ hd)).exists
    refine ⟨a.U i,a.u i,a.δ i,a.B i,a.actual i,a.left i,a.right i,h₁.le,?_,hg.1⟩
    exact (dist_triangle_right _ _ g).trans ((add_le_add h₂.le hfg.le).trans_eq (add_halves _))
  choose U u δ B ha hl hr hd hi hp using he
  have hm : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨hp 0,⟨⟨U,u,δ,B,ha,hl,hr,
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hd hm),
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hi hm)⟩⟩⟩

variable {γ X H T r : ℝ} {K : Set Point} {f : Data}

theorem determined (hT : 0 < T) (h : MixedGrid12.Later γ H K T)
    {S : ℝ → Data → Data}
    (hS : ∀ (g : Data) (a : Fragment γ X H K r g),
      Tendsto (a.atTime r) atTop (𝓝 (S r g)))
    (hf : Domain γ X H K r f) : S r f = op γ X H K r f := by
  obtain ⟨a⟩ := hf.2
  exact tendsto_nhds_unique (hS f a) (a.tendsto hT h (right_mem_Icc.mpr hf.1))

end Glass.Cauchy12
