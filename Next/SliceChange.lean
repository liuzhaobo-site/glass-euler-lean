import Next.SliceDensityLip
import Next.SliceRange
import Next.SliceFieldRegular

/-! §8.4. Joint control of the spatial generator by state and label matrices. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Matrix.Norms.Operator NNReal Classical Topology
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w : ℝ} {φ H₀ : ℝ → ℝ}

theorem sliceR_change (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ν → ℝ) (S : Finset κ) (Z Z' : Fin L → ℝ)
      (t t' : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ 1 → positiveTotal v'.2.1 ≤ 1 →
      (∫ x, ‖sliceR γ H₀ φ w Z Y S t v x - sliceR γ H₀ φ w Z' Y S t' v' x‖) ≤
      K * (dist v v' + dist (sliceField γ H₀ w Z S t v) (sliceField γ H₀ w Z' S t' v')) := by
  obtain ⟨D,hD,hd⟩ := sliceQ_lip_all (L := L) (κ := κ) (ν := ν) hφ hw zero_le_one
  obtain ⟨A,hA,ha⟩ := label_bounds hg
  refine ⟨Fintype.card (Labels (Fin L) κ ν) * (D*A+1*1),by positivity,?_⟩
  intro Y S Z Z' t t' v v' hv hv'
  have hq := sliceQ_spec hφ hw Y v
  have hp := sliceQ_spec hφ hw Y v'
  refine mix_increment (q := sliceQ φ w Y v) (p := sliceQ φ w Y v')
    (R := sliceField γ H₀ w Z S t v) (S := sliceField γ H₀ w Z' S t' v')
    (fun i => (hq i).2.2.1) (fun i => (hp i).2.2.1) (fun i => (hp i).2.1)
    ?_ ?_ (fun i => (ha _ (sliceField_label hc Z S t hv i)).1) ?_
  · intro i
    rw [(hp i).2.2.2]
    exact le_trans (Finset.single_le_sum (f := fun j => max (v'.2.1 j) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)) hv'
  · intro i
    exact (hd Y v v' hv hv' i).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right dist_nonneg) hD)
  · intro i
    rw [one_mul,← dist_eq_norm]
    exact (dist_le_pi_dist _ _ i).trans (le_add_of_nonneg_left dist_nonneg)

end Glass.LeafTable

