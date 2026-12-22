import Next.PairNorm
import Paper.Sections.Stop

open MeasureTheory Metric
open scoped ENNReal
namespace Glass

/-- Small data at the physical reference state yield simultaneous small
scales for the conserved variables and the Euclidean acoustic pair.
Both extended-real sizes are finite before passing to real numbers. -/
theorem passive_scale {γ K : ℝ} (hg : 1 < γ) (hK : 1 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Profile, Near 1 (reference γ) ε f →
      let p := reference γ
      let V := initialSize p f
      let A := initialSize (soundPair γ p) (soundPair γ ∘ f)
      0 ≤ V ∧ 0 ≤ A ∧ K*V ≤ 1 ∧ K*A ≤ 1/2 ∧
      ENNReal.ofReal V = eLpNorm (fun x => f x-p) ∞ (dx 1) + tv 1 f ∧
      ENNReal.ofReal A = eLpNorm (fun x => p2 γ (f x)-p2 γ p) ∞ (dx 1) +
        tv2 1 (fun x => p2 γ (f x)-p2 γ p) := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨C,hC⟩ := ((soundPair_smooth γ).mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall (reference γ) r) (isCompact_closedBall _ _)
  have hk := one_pos.trans_le hK
  let ε := min r ((1/2)/(K*((C:ℝ)+1)))
  have he : 0 < ε := by unfold ε; positivity
  have hb : K*(((C:ℝ)+1)*ε) ≤ 1/2 := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < K*((C:ℝ)+1))).mp (min_le_right _ _)
  refine ⟨ε,he,?_⟩
  intro f hf p V A
  obtain ⟨hv,hv',hev,_⟩ := exact_initial_size he.le hf
  have hm := near_map he hf (hC.mono (closedBall_subset_closedBall (min_le_left _ _)))
  obtain ⟨ha,ha',hea,_⟩ := exact_initial_size (mul_nonneg C.coe_nonneg he.le) hm
  refine ⟨hv,ha,?_,?_,hev,hea.trans (pair_norm γ f p).symm⟩
  · refine le_trans ?_ (hb.trans (by norm_num : (1/2:ℝ) ≤ 1))
    exact mul_le_mul_of_nonneg_left (hv'.trans
      (le_mul_of_one_le_left he.le (le_add_of_nonneg_left C.coe_nonneg))) hk.le
  exact (mul_le_mul_of_nonneg_left (ha'.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) he.le)) hk.le).trans hb

end Glass
