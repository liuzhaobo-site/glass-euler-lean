import Paper.Sections.ApproxMatching

/-! §6.2. A constant shift of the common entropy profile gives the
contact condition for the forward and reverse trials. -/

open MeasureTheory
namespace Glass

variable {γ b R C T H q v q' v' z : ℝ} {j : ℕ} {S : ℝ → ℝ}

theorem pair_of_shift (hg : 1 < γ) (hb : 0 < b) (hR : 0 < R) (hRC : R ≤ C)
    (hj : 1 ≤ j) (F U : Path)
    (hF : Budget 1 T (reference γ) (C*b) F)
    (hE : EntropyBudget γ 1 T (reference γ) (C*j*b^3) F)
    (h0 : SliceEq 1 (U 0) (const (reference γ)))
    (hB : Budget 1 H (reference γ) (R*b) U)
    (hD : EntropyBudget γ 1 H (reference γ) (R*b^3) U)
    (hu : SliceEq 1 (U H) (fun x => gasState γ q v (S x)))
    (hf : SliceEq 1 (F T) (fun x => gasState γ q' v' (S x - z))) :
    TrialPair γ T H (C*b) (C*j*b^3) (reference γ) F U := by
  have hCj : R ≤ C * j :=
    hRC.trans (le_mul_of_one_le_right (hR.le.trans hRC) (by exact_mod_cast hj))
  refine ⟨hF,hE,budget_mono hB (mul_le_mul_of_nonneg_right hRC hb.le),?_,h0,?_⟩
  · intro s hs
    exact (hD s hs).mono fun _ hx =>
      hx.trans (mul_le_mul_of_nonneg_right hCj (by positivity))
  · refine ⟨Real.exp q',Real.exp q,v',v,-z,?_⟩
    filter_upwards [hf,hu] with x hfx hux
    rw [hfx,hux,gasState_pressure hg,gasState_pressure hg,gasState_entropy hg,gasState_entropy hg]
    exact ⟨rfl,rfl,rfl,rfl,by ring⟩

end Glass
