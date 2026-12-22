import Next.MixedWave
open Set Real Metric Filter
open scoped NNReal Topology
noncomputable section
namespace Glass.Interaction12

/-- A smooth function vanishing on one axis is controlled by the small
coordinate times the total distance to the origin after subtraction of
its first-order term. The bound is uniform for unbalanced amplitudes. -/
theorem axis_rate {F : ℝ × ℝ → ℝ} {k : ℝ}
    (hf : ContDiffAt ℝ 2 F (0,0)) (hzero : ∀ y, F (0,y) = 0)
    (hjet : fderiv ℝ F (0,0) (1,0) = k) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      |F (a,b)-k*a| ≤ C*a*(a+b) := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ F) (0,0) := hf.fderiv_right (by decide)
  obtain ⟨C,U,hU,hC⟩ := hfd.exists_lipschitzOnWith
  have hdiff : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), ContDiffAt ℝ 2 F z := hf.eventually (by decide)
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem hU hdiff)
  refine ⟨r,(C:ℝ)+1,hr,by positivity,?_⟩
  intro a b ha ha' hb hb'
  let e : ℝ × ℝ := (1,0)
  let G (x : ℝ) := F (x,b)-k*x
  let G' (x : ℝ) := fderiv ℝ F (x,b) e-k
  have hball (x : ℝ) (hx : x ∈ Icc 0 a) : (x,b) ∈ closedBall (0,0) r := by
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hx.1,abs_of_nonneg hb]
    exact max_le (hx.2.trans ha') hb'
  have hder (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivWithinAt G (G' x) (Icc 0 a) x := by
    have hdiff' : ContDiffAt ℝ 2 F (x,b) := (hrU (hball x hx)).2
    have d := (hdiff'.differentiableAt (by decide)).hasFDerivAt
    have hline : HasDerivAt (fun z : ℝ => (z,b)) e x := (hasDerivAt_id' x).prodMk (hasDerivAt_const x b)
    have hd : HasDerivAt (fun z : ℝ => F (z,b)) (fderiv ℝ F (x,b) e) x := d.comp_hasDerivAt x hline
    have hk : HasDerivAt (fun z : ℝ => k*z) k x := by simpa using (hasDerivAt_id' x).const_mul k
    exact (hd.sub hk).hasDerivWithinAt
  have hnorm : ‖e‖ = 1 := by simp [e,Prod.norm_def]
  have hbound (x : ℝ) (hx : x ∈ Icc 0 a) : ‖G' x‖ ≤ (C:ℝ)*(a+b) := by
    have hf' := hC.norm_sub_le (hrU (hball x hx)).1 (hrU (mem_closedBall_self hr.le)).1
    have hdist : ‖(x,b)-(0,0)‖ ≤ a+b := by
      simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg hb]
      exact max_le (hx.2.trans (le_add_of_nonneg_right hb)) (le_add_of_nonneg_left ha)
    have he' := (fderiv ℝ F (x,b)-fderiv ℝ F (0,0)).le_opNorm e
    rw [hnorm,mul_one,sub_apply] at he'
    unfold G'
    rw [← hjet]
    exact he'.trans (hf'.trans (mul_le_mul_of_nonneg_left hdist C.coe_nonneg))
  have h := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩
  have hG₀ : G 0 = 0 := by simp [G,hzero]
  rw [hG₀,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg ha] at h
  unfold G at h
  exact h.trans (by nlinarith [mul_nonneg ha (add_nonneg ha hb)])
end Glass.Interaction12
