import Paper.Sections.FirstPass
import Paper.Sections.CutAggregate
import Paper.Sections.CutBudget

/-! §9.3. Integrate a scalar bound for the normalized cut primitives.
No time selection of the primitives is needed. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ : ℝ → ℝ}

def PrimitiveBound (f : ℝ → GasMatrix) (D : ℝ) : Prop :=
  ∃ P : ℝ → GasMatrix, IntegrableOn P (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, ‖P x‖) ≤ D ∧
    ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, P x-P y = ∫ z in y..x, f z

theorem cut_transport_budget (hg : 1 < γ) (hH : 0 ≤ H) (hp : IsCutProfile H₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      IsLeafKernel φ → 0 < N → meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) →
      (∀ l, F.a.φ l = leafShape φ (meshWidth 0 N ^ 5)) →
      SharedSpeed F.a H₀ (meshWidth 0 N) →
      ∃ D : ℝ → ℝ, IntegrableOn D (Ioo 0 H) ∧
        (∫ t in Ioo 0 H, D t) ≤ K*meshWidth 0 N*(bandsMass F.a F.d F.k 0)^3 ∧
        ∀ t ∈ Icc 0 H, 0 ≤ D t ∧
          PrimitiveBound (fun z => ∑ l, cutLeafSource γ F.a F.U H₀ N t l z) (D t) := by
  have hu : IsUnit (stateMatrix γ (reference γ)) := gasMatrix_isUnit _ _ _ _
  obtain ⟨r,M,hr,_,hM,hinv⟩ := uniform_inverse hu
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨β,_,hβ,_,hs⟩ := run_system hg hH
  obtain ⟨η,C,hη,hC,hcut⟩ := cut_budget hg hH hp
  have hM' : 0 < M := one_pos.trans_le hM
  refine ⟨min β (min (δ/11) η),2*M^2*C,by positivity,by positivity,?_⟩
  intro b hb c hcb κ ν _ _ L N n F φ hv hsign hφ hN hw hf hgroup
  obtain ⟨hβ',h'⟩ := le_min_iff.mp hb.2
  obtain ⟨hδ',hη'⟩ := le_min_iff.mp h'
  have hV : 0 ≤ 11*b := mul_nonneg (by norm_num) hb.1.le
  have hsys := (hs b ⟨hb.1,hβ'⟩ c hcb hv hsign).1
  obtain ⟨hi,hn,ht⟩ := hcut b ⟨hb.1,hη'⟩ c hcb hv N
  have hw' := hw.1
  refine ⟨_,(hi.const_mul (2*M^2)).const_mul (meshWidth 0 N),?_,?_⟩
  · rw [integral_const_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ 2*M^2)) hw'.le).trans_eq (by ring)
  intro t hmem
  have hZ (z) := hinv _ (hz (11*b) ⟨hV,by linarith⟩ hsys t hmem z)
  exact ⟨mul_nonneg hw'.le (mul_nonneg (by positivity) (hn t hmem)),
    cut_aggregate hN hp hw hmem hgroup hφ hf
      (continuous_iff_continuousAt.mpr fun x => (hv.motion.spatial t hmem x).continuousAt)
      (fun x => (hZ x).1) hM'.le (fun x => (hZ x).2.1) (fun x => (hZ x).2.2)⟩

end Glass
