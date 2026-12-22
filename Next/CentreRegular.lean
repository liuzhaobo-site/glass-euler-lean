import Next.CentreField
import Next.LeftRegular

/-! §8.4. Regularity of both centre blocks of the vector field.
No regularity of the source field or activity assumption is needed here. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C K D : ℝ} {N : ℕ} {H₀ φ : ℝ → ℝ}

theorem SpeedRange.centre_lip (h : SpeedRange γ r δ C K D) (H : ℝ) (n : ℕ)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N) :
    ∃ A : ℝ≥0, ∀ {M B c b : ℝ} {σ : Order H N n}, B ≤ δ →
      ∀ (G : SourceField c b σ) j P p y t,
        LipschitzOnWith A (fun v => (centreField γ H₀ φ G j P p y t v).1)
          (massRegion γ M B r H N n) := by
  obtain ⟨A,hA,ha⟩ := h.left_lip (count H N n) (TrialLabels H N n) (Fin (10*N)) hg hc hφ hw
  obtain ⟨E,hE,he⟩ := h.right_lip (count H N n) (TrialLabels H N n) (Fin (10*N)) hg hc hφ hw
  refine ⟨⟨max A E,by positivity⟩,?_⟩
  intro M B c b σ hB G j P p y t
  refine LipschitzOnWith.of_dist_le_mul fun v hv v' hv' => ?_
  have h₁ := le_trans hv.2.1 hB
  have h₂ := le_trans hv'.2.1 hB
  rw [Prod.dist_eq]
  apply max_le
  · refine (dist_pi_le_iff (by positivity)).mpr fun l => ?_
    rw [Real.dist_eq]
    exact (ha (leftStart σ p) (meshCenter N) (principalSet H N n) P t v v'
      h₁ h₂ hv.2.2 hv'.2.2 l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [Real.dist_eq]
    exact (he (leftStart σ p) (meshCenter N) (principalSet H N n)
      (TrialLabels.table H N n).time (launchTime j) t v v' h₁ h₂ hv.2.2 hv'.2.2 i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

variable {H M B c b : ℝ} {n : ℕ} {σ : Order H N n}

theorem SpeedRange.centre_continuous (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (hB : B ≤ δ) (G : SourceField c b σ) (j : LaunchBatch H N) (P : CutPattern (count H N n))
    (v : EState H N n) (hv : v ∈ massRegion γ M B r H N n) :
    Continuous (fun q : (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n) =>
      (centreField γ H₀ φ G j P q.1.1 q.2 q.1.2 v).1) := by
  let f := fun q : (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n) =>
    (leftStart σ q.1.1,q.1.2)
  have hf : Continuous f :=
    ((continuous_leftStart σ).comp continuous_fst.fst).prodMk continuous_fst.snd
  have h₁ := le_trans hv.2.1 hB
  let Y := meshCenter N
  let S := principalSet H N n
  let τ := (TrialLabels.table H N n).time
  have ha : Continuous (fun q : (Fin (count H N n) → ℝ) × ℝ =>
      leftVelocity γ H₀ φ (meshWidth 0 N) q.1 Y S P q.2 v) :=
    continuous_pi fun l => h.left_continuous hg hc hφ hw Y S P v h₁ hv.2.2 l
  have hd : Continuous (fun q : (Fin (count H N n) → ℝ) × ℝ =>
      rightVelocity γ H₀ φ (meshWidth 0 N) q.1 Y S τ (launchTime j) q.2 v) :=
    continuous_pi fun i => h.right_continuous hg hc hφ hw Y S τ (launchTime j) v h₁ hv.2.2 i
  have hh := (ha.prodMk hd).comp hf
  simp only [Function.comp_def,f,Y,S,τ] at hh
  simp only [centreField]
  exact hh

end Glass.LeafTable
