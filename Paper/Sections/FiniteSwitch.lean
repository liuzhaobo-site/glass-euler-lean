import Paper.Sections.Compatibility

/-! §8.4. Glue the estimates on the closed pieces adjoining finitely many
cut and launch times. The distance at a switch uses the same value of z
from both sides. -/
open Set MeasureTheory
open scoped NNReal Matrix.Norms.Operator
namespace Glass
variable {H : ℝ}

/-- The triangle inequality is only needed on the time interval.
This also works for distances between spatial profiles modulo null sets. -/
private theorem finite_switch_bound (D : ℝ → ℝ → ℝ) (S : Finset ℝ) (L : ℝ)
    (hz : ∀ s, D s s = 0) (hc : ∀ s t, D s t = D t s)
    (hd : ∀ s ∈ Icc 0 H, ∀ u ∈ Icc 0 H, ∀ t ∈ Icc 0 H, D s t ≤ D s u + D u t)
    (h : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s < t →
      (∀ u ∈ S, u ∉ Ioo s t) → D s t ≤ L * dist s t) :
    ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, D s t ≤ L * dist s t := by
  have glue (U : Finset ℝ) : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s < t →
      (∀ u ∈ S, u ∈ Ioo s t → u ∈ U) → D s t ≤ L * dist s t := by
    induction U using Finset.induction_on with
    | empty =>
      exact fun s hs t ht hst hu => h s hs t ht hst fun u hu' hmem =>
        Finset.notMem_empty u (hu u hu' hmem)
    | @insert u U _ ih =>
      intro s hs t ht hst hu
      by_cases hm : u ∈ Ioo s t
      · have hI : u ∈ Icc 0 H := ⟨hs.1.trans hm.1.le,hm.2.le.trans ht.2⟩
        have h₁ := ih s hs u hI hm.1 (fun v hv hx =>
          (Finset.mem_insert.mp (hu v hv ⟨hx.1,hx.2.trans hm.2⟩)).resolve_left hx.2.ne)
        have h₂ := ih u hI t ht hm.2 (fun v hv hx =>
          (Finset.mem_insert.mp (hu v hv ⟨hm.1.trans hx.1,hx.2⟩)).resolve_left hx.1.ne')
        refine (hd s hs u hI t ht).trans ((add_le_add h₁ h₂).trans_eq ?_)
        rw [← mul_add,Real.dist_eq,Real.dist_eq,Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hm.1.le),abs_of_nonpos (sub_nonpos.mpr hm.2.le),
          abs_of_nonpos (sub_nonpos.mpr hst.le)]
        ring
      exact ih s hs t ht hst fun v hv hx =>
        (Finset.mem_insert.mp (hu v hv hx)).resolve_left (fun he => hm (he ▸ hx))
  intro s hs t ht
  rcases lt_trichotomy s t with he|rfl|he
  · exact glue S s hs t ht he fun _ h _ => h
  · simp [hz]
  rw [hc,dist_comm]
  exact glue S t ht s hs he fun _ h _ => h

theorem finite_switch_lipschitz {X : Type*} [PseudoMetricSpace X]
    (z : ℝ → X) (S : Finset ℝ) (K : ℝ≥0)
    (h : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s < t →
      (∀ u ∈ S, u ∉ Ioo s t) → dist (z s) (z t) ≤ K * dist s t) :
    LipschitzOnWith K z (Icc 0 H) := by
  apply LipschitzOnWith.of_dist_le_mul
  exact finite_switch_bound (fun s t => dist (z s) (z t)) S K
    (fun _ => dist_self _) (fun _ _ => dist_comm _ _)
    (fun _ _ _ _ _ _ => dist_triangle _ _ _) h

attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

/-- The spatial measure can be the full line or a restricted interval. -/
theorem finite_switch_l1 {μ : Measure ℝ}
    (Z : ℝ → ℝ → GasMatrix) (S : Finset ℝ) (L : ℝ)
    (hi : ∀ s ∈ Icc 0 H, Integrable (Z s) μ)
    (h : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s < t →
      (∀ u ∈ S, u ∉ Ioo s t) → (∫ x, ‖Z s x - Z t x‖ ∂μ) ≤ L * dist s t) :
    ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, (∫ x, ‖Z s x - Z t x‖ ∂μ) ≤ L * dist s t := by
  refine finite_switch_bound (fun s t => ∫ x, ‖Z s x - Z t x‖ ∂μ) S L ?_ ?_ ?_ h
  · intro s
    simp
  · exact fun s t => integral_congr_ae (Filter.Eventually.of_forall fun x =>
      norm_sub_rev (Z s x) (Z t x))
  intro s hs u hu t ht
  have h₁ := ((hi s hs).sub (hi u hu)).norm
  have h₂ := ((hi u hu).sub (hi t ht)).norm
  simp only [Pi.sub_apply] at h₁ h₂
  rw [← integral_add h₁ h₂]
  exact integral_mono ((hi s hs).sub (hi t ht)).norm (h₁.add h₂)
    fun x => norm_sub_le_norm_sub_add_norm_sub (Z s x) (Z u x) (Z t x)

end Glass
