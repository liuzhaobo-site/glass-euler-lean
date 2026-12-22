import Next.AcousticLimit
import Next.PairNorm

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

/-- Convert the representative estimate into the same essential norm as the
one used for the initial Riemann construction. -/
theorem acoustic_essential {F : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hb : ∀ n, (⨆ x ∈ Icc (0:ℝ) 1, ENNReal.ofReal ‖F n x‖) +
      eVariationOn (F n) (Icc 0 1) ≤ ENNReal.ofReal M)
    (hi : ∀ n, Integrable (F n) (dx 1)) (hu : Integrable u (dx 1))
    (ht : Tendsto (fun n => ∫ x, ‖F n x - u x‖ ∂dx 1) atTop (𝓝 0)) :
    eLpNorm u ∞ (dx 1) + tv2 1 u ≤ ENNReal.ofReal M := by
  have hb' (n : ℕ) : (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal ‖F n x‖) +
      eVariationOn (F n) (Ioo 0 1) ≤ ENNReal.ofReal M :=
    le_trans (add_le_add
      (iSup_le fun x => iSup_le fun hx => le_iSup₂_of_le x (Ioo_subset_Icc_self hx) le_rfl)
      (eVariationOn.mono _ Ioo_subset_Icc_self)) (hb n)
  obtain ⟨g,hg,H⟩ := acoustic_limit hb' hi hu ht
  refine le_trans (add_le_add ?_ ?_) H
  · rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hg,show ∀ᵐ x ∂dx 1, x ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with x hx h
    rw [hx,← ofReal_norm]
    exact le_iSup₂_of_le x h le_rfl
  · exact iInf_le (fun r : {r : ℝ → EuclideanSpace ℝ (Fin 2) // u =ᵐ[dx 1] r} =>
      eVariationOn r.val (Ioo 0 1)) ⟨g,hg⟩

end Glass

