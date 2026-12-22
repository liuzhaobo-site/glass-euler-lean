import Next.EntropyExtension
import Next.EntropySamples

/-! Read the middle-half entropy means continuously at every trial.
The Lipschitz extension is used away from fixed points only. -/
open MeasureTheory Set
namespace Glass

variable {γ C H c b : ℝ} {k n : ℕ}

theorem reverse_sampler (hg : 1 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {C H c b : ℝ} {k n : ℕ} {d : ReverseData k c b},
      0 ≤ H → 0 < n → C*b ≤ ρ → ReverseConditions γ C H d →
      ∃ star : Weights k c b × d.domain → CellMeans n, Continuous star ∧
        ∀ w y, d.update (w,y) = y →
          ∀ (q v : ℝ) (S : ℝ → ℝ),
          SliceEq 1 (d.path (w,y) H) (fun x => gasState γ q v (S x)) →
          star (w,y) = midSamples n S := by
  obtain ⟨ρ,hρ,E,K,hE,hread⟩ := entropy_extension hg
  refine ⟨ρ,hρ,?_⟩
  intro C H c b k n d hH hn hsmall hd
  refine ⟨_,trial_samples_continuous hd.2.2.2.2.1 hH hn hE,?_⟩
  intro w y hy q v S he
  have hb := (hd.2.2.2.2.2 w y hy).2.1.2 H (right_mem_Icc.mpr hH)
  have ha := hread (d.path (w,y) H) ⟨hb.1,hb.2.trans (ENNReal.ofReal_le_ofReal hsmall)⟩
  have hx : (fun x => E (d.path (w,y) H x)) =ᵐ[dx 1] S := by
    filter_upwards [ha,he] with x hx hz
    exact hx.trans ((congrArg (entropy γ) hz).trans (gasState_entropy hg q v _))
  funext i
  unfold midSamples midMean
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (midCell_subset (by omega : 2 ≤ n+1) i.isLt) hx)

end Glass
