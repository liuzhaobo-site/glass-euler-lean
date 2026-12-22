import Paper.Sections.VelocityGap
import Paper.Sections.EnvelopeMass
import Paper.Sections.GapTranslate

/-! §8.3. At an ordered pair of edges, use the velocity formulas
to estimate the actual derivative of the gap. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ σ V : ℝ}

/-- The left group starts at a. Compare its right edge b for a-waves,
or b=a for d-waves, with the next left edge d. An empty I accounts
for an ordinary left d label. -/
def EdgeEvolution (γ σ V b d v w : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ (n k : ℕ) (a r : ℝ) (φ : ℝ → ℝ) (m M Y : Fin n → ℝ) (I : Finset (Fin n))
    (p : Fin k → ℝ → ℝ) (R : Fin k → GasMatrix) (U : Profile) (N E G : ℝ),
    let q := fun i x => M i * leafShape φ r (x-Y i)
    a ≤ b ∧ IsLeafKernel φ ∧ 0 < r ∧
    (∀ i, m i ∈ Icc (0:ℝ) (2*V)) ∧ (∀ i, 0 ≤ M i) ∧
    (∀ i ∈ I, a ≤ Y i-r ∧ Y i+r ≤ d) ∧
    (∀ i, SpeedLabel γ V (R i)) ∧ (∀ i, Continuous (p i)) ∧
    (∀ i x, 0 ≤ p i x) ∧ (∀ x, Q x = ∑ i, p i x) ∧
    (∀ x, HasDerivAt (fun y => stateMatrix γ (U y))
      (stateMatrix γ (U x)*speedMix γ σ q m p R x) x) ∧
    0 ≤ N ∧ (G-E = ∫ x in a..b, labelRateSum γ p R x) ∧
    v = σ*waveModulus γ σ (U a) (∑ i ∈ I, M i) E ∧ w = σ*waveModulus γ σ (U d) N G

theorem EdgeEvolution.loss (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1) (hs : 2*V ≤ 1/2)
    {b d v w : ℝ} {Q : ℝ → ℝ} (hbd : b ≤ d)
    (hv : |v| ≤ 3/2) (hw : |w| ≤ 3/2) (he : EdgeEvolution γ σ V b d v w Q) :
    -(3/2)*(∫ z in (0:ℝ)..d-b, Q (b+z)) ≤ w-v := by
  obtain ⟨n,k,a,r,φ,m,M,Y,I,p,R,U,N,E,G,he⟩ := he
  let q := fun i x => M i * leafShape φ r (x-Y i)
  obtain ⟨hab,hφ,hr,hm,hM,henv,hR,hp,hp',hQ,hz,hN,hcut,rfl,rfl⟩ := he
  have hh (x : ℝ) (hx : 0 < x) (hb : |σ*x| ≤ 3/2) : x ≤ 3/2 := by
    rw [abs_mul,abs_of_pos hx] at hb
    rcases hσ with rfl|rfl <;> simpa using hb
  have hq (i) : Continuous (q i) :=
    continuous_const.mul (leafShape_translate hφ hr (Y i)).1.continuous
  have hi (i) : Integrable (q i) := (leaf_density_integral (y := Y i) hφ hr (hM i)).1
  have hn (i) : ∀ x, 0 ≤ q i x := (leaf_density_integral (y := Y i) hφ hr (hM i)).2.1
  have heq : (∫ z in (0:ℝ)..d-b, Q (b+z)) = ∫ x in b..d, ∑ i, p i x := by
    rw [intervalIntegral.integral_comp_add_left Q b,add_zero,show b+(d-b)=d by ring]
    simp_rw [hQ]
  rw [heq]
  exact velocity_gap hg hσ hab hbd hs hm hR hq hp hi hn hp' hz
    (Finset.sum_nonneg (fun i _ => hM i)) hN
    (envelope_mass (Y := Y) hφ hr (hab.trans hbd) hM (fun _ _ => rfl) I henv)
    hcut (hh _ (waveModulus_pos hg _ _ _ _) hv) (hh _ (waveModulus_pos hg _ _ _ _) hw)

end Glass
