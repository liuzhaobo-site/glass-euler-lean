import Next.PrefixCentres
import Next.PrefixMean

/-! Only the strict positive-mass bound remains for the continuation test.
The width allowed for the mean drift is fixed before choosing the mesh. -/
noncomputable section
open Set MeasureTheory
open scoped Classical NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ r δ C w : ℝ} {φ H₀ : ℝ → ℝ} {L N : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]

variable {K D H c b B : ℝ} {n : ℕ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}

def PrefixCap (γ : ℝ) (H₀ φ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (G : CellField c b σ) (r B : ℝ) : Prop :=
  ∀ (p : Branch c b σ) (t : ℝ), t ∈ Icc 0 H → ∀ u : ℝ → EState H N n,
    u 0 = initialState γ σ p → AbsolutelyContinuousOnInterval u 0 t →
    (∀ s ∈ Icc 0 t, u s ∈ massRegion γ (4*H) B r H N n) →
    PrefixSteps (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ G))) p u t →
    positiveTotal (u t).2.1 < B

theorem SpeedRange.inward_of_cap (h : SpeedRange γ r δ C K D) (hg : 1 < γ)
    (hH : 512 ≤ H) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
    ∀ {N n : ℕ} {c b : ℝ} {σ : Order H N n}
      {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {H₀ φ : ℝ → ℝ},
      IsCutProfile H₀ → IsLeafKernel φ → ∀ {G : CellField c b σ} {B : ℝ}, B ∈ Ioc 0 η →
      PrefixCap γ H₀ φ hw G r B →
      InwardRegion (sampled H₀ hw (centreField γ H₀ φ (cellSource γ H₀ φ G)))
        (initialState γ σ) (massRegion γ (4*H) B r H N n) := by
  obtain ⟨J,hJ,hj⟩ := h.prefix_mean hg
  have hpos : 0 < H := by linarith
  have hr := h.radius
  have hδ := h.mass
  refine ⟨min δ (r/(2*J*H)),by positivity,min_le_left _ _,?_⟩
  intro N n c b σ hw H₀ φ hc hφ G B hB hcap p t ht u h₀ ha hm hs
  obtain ⟨hd,hb⟩ := le_min_iff.mp hB.2
  refine mem_interior_totalRegion (h.prefix_centres hg hc hφ hH hd ht h₀ ha hm hs)
    (hcap p t ht u h₀ ha hm hs) ?_
  rw [Metric.mem_ball,dist_eq_norm]
  refine (hj hc hφ hd ht h₀ ha hm hs).trans_lt ?_
  have hbh := (le_div_iff₀ (by positivity : 0 < 2*J*H)).mp hb
  refine (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hJ.le hB.1.le)).trans_lt ?_
  linarith

end Glass.LeafTable
