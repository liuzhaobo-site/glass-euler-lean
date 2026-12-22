import Paper.Sections.ReconstructionStable
import Paper.Sections.RunMeanLip

/-! §8.2. The time constant for a fixed mesh may depend on that mesh. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

open scoped NNReal
variable {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix}
    {q : ℝ → ι → ℝ → ℝ} {v : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix} {D K : ℝ}

def MixVariation (H : ℝ) (q : ℝ → ι → ℝ → ℝ) (R : ℝ → ι → GasMatrix) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
    (∫ x, ‖mixR (fun i => q s i x) (R s) - mixR (fun i => q t i x) (R t)‖) ≤ L * dist s t

theorem TrialSystem.time_lipschitz (sys : TrialSystem γ H V D p U A q v R)
    (hv : 0 ≤ V) (hs : 2*V ≤ 1/2) (hK : 0 < K) (hk : 2*K*V ≤ 1/2)
    (hb : ∀ M, LabelField γ M → ‖M‖ ≤ K) (hB : 0 ≤ B)
    (hz : ∀ t ∈ Icc 0 H, ∀ x, ‖trialZ γ U t x‖ ≤ B)
    (hm : MixVariation H q R) :
    ∃ J : ℝ≥0, ∀ x, LipschitzOnWith J (fun t => trialZ γ U t x) (Icc 0 H) := by
  obtain ⟨L,hL,hΔ⟩ := hm
  have ha := sys.mean_lipschitz hv hs hK hb hB hz
  let F := fun t x => mixR (fun i => q t i x) (R t)
  have hcont (t) (ht : t ∈ Icc 0 H) : Continuous (F t) :=
    continuous_finsetSum _ fun i _ => (sys.density t ht i).1.smul continuous_const
  have hmix (t) (ht : t ∈ Icc 0 H) := mix_integral (q t) (R t)
    (fun i => (sys.density t ht i).2.1) (fun i => (sys.density t ht i).2.2)
    hK (sys.fields hs hb t ht) (sys.mass t ht)
  refine ⟨⟨2*(B*(4*K*V)+B*L),by positivity⟩,?_⟩
  intro x
  apply LipschitzOnWith.of_dist_le_mul
  intro s h₁ t h₂
  rw [dist_eq_norm]
  have hn := ha.dist_le_mul s h₁ t h₂
  rw [dist_eq_norm] at hn
  change ‖A s - A t‖ ≤ B*(4*K*V)*dist s t at hn
  change _ ≤ 2*(B*(4*K*V)+B*L)*dist s t
  apply (reconstruction_stable (sys.spatial s h₁) (sys.spatial t h₂)
    (hcont s h₁) (hcont t h₂) (hmix s h₁).1 (hmix t h₂).1 ((hmix s h₁).2.trans hk)
    (hz t h₂) (sys.mean s h₁) (sys.mean t h₂) x).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add hn
    (mul_le_mul_of_nonneg_left (hΔ s h₁ t h₂) hB)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Glass
