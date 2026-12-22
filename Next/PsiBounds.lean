import Next.RiemannCurve

open Set Metric
namespace Glass

theorem psi_bounds {γ : ℝ} (hg : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| ≤ δ →
      1/2 ≤ deriv (wavePsi γ) s ∧ |wavePsi γ s| ≤ 2*|s| := by
  have hf := wavePsi_smooth hg
  have hd := (hf.continuous_deriv (by decide)).continuousAt (x := 0)
  have h₀ : deriv (wavePsi γ) 0 ∈ Ioo (1/2 : ℝ) 2 := by
    rw [(wavePsi_deriv hg).deriv]
    norm_num
  obtain ⟨δ,hδ,h⟩ := nhds_basis_closedBall.mem_iff.mp (hd (isOpen_Ioo.mem_nhds h₀))
  have hb (x : ℝ) (hx : x ∈ Icc (-δ) δ) : deriv (wavePsi γ) x ∈ Ioo (1/2 : ℝ) 2 := by
    apply h
    simpa only [mem_closedBall, Real.dist_eq, sub_zero] using abs_le.mpr hx
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have hs' : s ∈ Icc (-δ) δ := abs_le.mp hs
  refine ⟨(hb s hs').1.le,?_⟩
  have hnorm (x : ℝ) (hx : x ∈ Icc (-δ) δ) : ‖deriv (wavePsi γ) x‖ ≤ 2 := by
    obtain ⟨hl,hu⟩ := hb x hx
    rw [Real.norm_eq_abs,abs_of_pos (by linarith only [hl])]
    exact hu.le
  have he := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf.differentiable (by decide) x) hnorm
    (show (0 : ℝ) ∈ Icc (-δ) δ from ⟨(neg_lt_zero.mpr hδ).le,hδ.le⟩) hs'
  simpa only [wavePsi_zero hg,sub_zero,Real.norm_eq_abs] using he

end Glass
