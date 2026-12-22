import GraphEstimate12
import RunCost12

/-! The differential criterion in (4.5) and the limiting trace
continuity estimate. Histories can vary with the approximation index. -/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {γ X δ C S D B M h κ L H : ℝ} {K : Set (ℝ × ℝ × ℝ)}
  {Γ : ℝ → ℝ} {J : ℝ≥0}

/-- On a stationary front no derivative of Γ at the corner is needed. -/
theorem slope_of_chain (hl : LipschitzWith J Γ)
    (h : ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
      ∀ᵐ t ∂volume.restrict (Icc (G.t k) (G.t (k+1))),
        ((G.b k).s j = 0 ∧ κ ≤ 1) ∨
          ∃ w, HasDerivAt Γ w (slabPos (G.b k) t j) ∧ κ ≤ 1-w*(G.b k).s j) :
    Slope G Γ κ := by
  intro k hk j
  let Y := fun t => slabPos (G.b k) t j
  have hY : LipschitzWith ‖(G.b k).s j‖₊ Y := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Y,slabPos,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      coe_nnnorm,Real.norm_eq_abs,le_refl]
  refine ⟨⟨_,(hl.comp hY).lipschitzOnWith⟩,?_⟩
  filter_upwards [h k hk j] with t ht
  rcases ht with ⟨hs,hκ⟩|⟨w,hw,hκ⟩
  · refine ⟨0,?_,by simpa using hκ⟩
    simp only [slabPos,hs,zero_mul,add_zero]
    exact hasDerivAt_const t _
  have hv : HasDerivAt Y ((G.b k).s j) t := by
    simpa only [Y,slabPos,mul_one,id] using
      (((hasDerivAt_id t).const_mul ((G.b k).s j)).const_add ((G.b k).a j))
  exact ⟨_,hw.comp t hv,hκ⟩

def Tracked (γ H : ℝ) (K : Set (ℝ × ℝ × ℝ)) (Γ : ℝ → ℝ) (κ : ℝ) (U : Path) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (X δ B C M : ℝ) (m : ℕ) (r : Run G ι γ X δ C 2 K m),
    r.total ≤ H ∧ G.Evolves γ δ M B 2 K (reference γ) U ∧ Slope G Γ κ

theorem budget (hg : 1 < γ) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {H L κ h : ℝ} {Γ : ℝ → ℝ} {U V : Path},
      0 < κ → 0 < h → h ≤ 4 → Measurable Γ →
      (∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8) →
      Tracked γ H K Γ κ U → Tracked γ H K Γ κ V →
      l1 L (graphTrace Γ U) (graphTrace Γ V) ≤
        D*H*h/κ + h⁻¹ * ∫ t in Ioo (0:ℝ) 8, l1 L (U t) (V t) := by
  obtain ⟨D,hD,est⟩ := actual_estimate hg hK
  refine ⟨8*D,by positivity,?_⟩
  rintro H L κ h Γ U V hk hh hh' hΓ hΓ' ⟨_,_,_,_,_,_,_,_,_,_,r,hR,he,hf⟩
    ⟨_,_,_,_,_,_,_,_,_,_,q,hQ,he',hf'⟩
  refine (est r q he he' (by norm_num) hk hh hh' hΓ hΓ' hf hf').trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hR hQ)
    (by positivity : 0 ≤ 2*h)) (by positivity : 0 ≤ D*(2/κ))).trans_eq (by ring)

theorem stability (hg : 1 < γ) (hK : IsCompact K)
    {α : Type*} {F : Filter α} {U V : α → Path}
    (hk : 0 < κ) (hH : 0 ≤ H) (hΓ : Measurable Γ)
    (hΓ' : ∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8)
    (hU : ∀ᶠ n in F, Tracked γ H K Γ κ (U n))
    (hV : ∀ᶠ n in F, Tracked γ H K Γ κ (V n))
    (he : Tendsto (fun n => ∫ t in Ioo (0:ℝ) 8, l1 L (U n t) (V n t)) F (𝓝 0)) :
    Tendsto (fun n => l1 L (graphTrace Γ (U n)) (graphTrace Γ (V n))) F (𝓝 0) := by
  obtain ⟨D,hD,est⟩ := budget hg hK
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := D*H/κ
  have ha : 0 ≤ A := by unfold A; positivity
  let r := min 4 (ε/2/(A+1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : D*H*r/κ ≤ ε/2 := by
    rw [show D*H*r/κ = A*r by unfold A; ring]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans
      ((le_div_iff₀' (by positivity : 0 < A+1)).mp (min_le_right _ _))
  have hlim := he.const_mul r⁻¹
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)),hU,hV] with n hn hu hv
  have hnn : 0 ≤ l1 L (graphTrace Γ (U n)) (graphTrace Γ (V n)) :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  exact (est hk hr (min_le_left _ _) hΓ hΓ' hu hv).trans_lt
    ((add_lt_add_of_le_of_lt hr' hn).trans_eq (add_halves ε))

end Glass.Evolution12.Run.Graph
