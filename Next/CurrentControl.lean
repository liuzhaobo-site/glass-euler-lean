import Next.GasRange
import Paper.Sections.SystemControl

/-! §§7.3–7.4. Test the columns on the current profile, without a
bound on the sum of running maxima of the individual labels. -/
noncomputable section
open Set Real
open scoped Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem current_control {γ : ℝ} (hg : 1 < γ) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ V ∈ Ioc (0:ℝ) V₀, ∀ z : ℝ → Glass.State,
      Continuous (fun x => stateMatrix γ (z x)) →
      (∀ x, ‖stateMatrix γ (z x) - stateMatrix γ (reference γ)‖ ≤ V) →
      ColumnControl γ V (stateMatrix γ (reference γ) 0 0) (fun x => stateMatrix γ (z x)) ∧
      ∀ x, stateMatrix γ (z x) 0 0 ∈ Icc (stateMatrix γ (reference γ) 0 0/2)
        (2*stateMatrix γ (reference γ) 0 0) := by
  let p := reference γ
  let P := stateMatrix γ p
  let h := P 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨r,d,hr,hd,hcol⟩ := column_control hg (log (pressure γ p)) (entropy γ p) zero_lt_one
  have he : gasMatrix γ (log (pressure γ p)) 0 (entropy γ p) = P := rfl
  refine ⟨min d (h/2),lt_min hd (half_pos hh),?_⟩
  intro V hv z hz hn
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp hv.2
  constructor
  · exact hcol P (by rw [he,sub_self,norm_zero]; exact hr.le) V hv.1.le hv₁ _ hz
      (fun x => by rw [one_mul]; exact hn x) (fun x => state_tri γ (z x))
  · intro x
    have e : |stateMatrix γ (z x) 0 0 - h| ≤ h/2 :=
      (gasMatrix_entry_le (stateMatrix γ (z x) - P) 0 0).trans ((hn x).trans hv₂)
    change stateMatrix γ (z x) 0 0 ∈ Icc (h/2) (2*h)
    constructor <;> linarith only [hh,abs_le.mp e]

end Glass.LeafTable
