import Paper.Sections.CellCorrection

/-! §9.3. The mesh contains each full envelope reaching the physical interval,
including envelopes meeting only an endpoint. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ H t w : ℝ} {L N : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {U : Path} {l : Fin L}

abbrev waveGroup (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  groupClass H₀ w (fun i => a.X i 0) t l

def envelopeHits (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) : Prop :=
  ∃ i j : waveGroup a H₀ w t l, ∃ x ∈ Icc (0:ℝ) 1,
    a.X i t-w^5 ≤ x ∧ x ≤ a.X j t+w^5

theorem envelope_contains (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w) (he : envelopeHits a H₀ w t l)
    (k : waveGroup a H₀ w t l) :
    Icc (a.X k t-w^5) (a.X k t+w^5) ⊆ Icc (-(1:ℝ)/8) (9/8) := by
  obtain ⟨i,j,x,hx,hleft,hright⟩ := he
  have near (v : waveGroup a H₀ w t l) := abs_le.mp
    (a.group_distance hc hw.1 ht hs.1 hs.2.1 v.property (hs.2.2 l v))
  have h₀ := hw.1
  have h₁ := hw.2
  have hpow : w^5 ≤ w/16 := by
    have h := pow_le_pow_left₀ h₀.le h₁ 4
    rw [pow_succ]
    nlinarith only [h₀,mul_le_mul_of_nonneg_right h h₀.le]
  intro y hy
  constructor <;> linarith [near i,near j,near k,hx.1,hx.2,hy.1,hy.2]

theorem envelope_supported (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w) (he : envelopeHits a H₀ w t l)
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (w^5))
    (k : waveGroup a H₀ w t l) :
    ∀ x ∉ Icc (-(1:ℝ)/8) (9/8), a.labelDensity t x k = 0 := by
  intro x hx
  have hd : w^5 ≤ |x-a.X k t| := by
    by_contra! h
    exact hx (envelope_contains hc hw ht hs he k (by
      constructor <;> linarith [abs_lt.mp h]))
  rw [TrialBand.labelDensity,hf,leafShape_zero hφ (pow_pos hw.1 _) hd,mul_zero]

end Glass
