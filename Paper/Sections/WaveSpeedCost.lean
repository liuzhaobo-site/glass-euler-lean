import Paper.Sections.WaveMatrix

/-! §9.3. The restoration of the velocity exponential costs the
swept transverse mass uniformly over the classes at the given time. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem wave_speed_difference {p : State} {V J : ℝ} (hg : 1 < γ)
    (hv : F.Valid γ p c b) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (sys : TrialSystem γ H V J p F.U F.A (bandsQ F.a F.d F.k) F.v F.R)
    (hV : 2*V ≤ 1/2) (hm : WaveMotion γ F H₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l,
      |waveReference γ F H₀ t l| ≤ 6 ∧
      ∀ i : waveGroup F.a H₀ (meshWidth 0 N) t l,
        |F.v t (la i) - waveReference γ F H₀ t l| ≤
          4*(sweptCost F.a F.d (meshWidth 0 N) t + sweptCost F.a F.k (meshWidth 0 N) t) := by
  filter_upwards [hm,ae_restrict_mem measurableSet_Icc] with s he ht
  intro l
  have he₁ := (sys.correction_bound hg hV ht (precedingWaves F.a H₀ (meshWidth 0 N) s l)).trans
    (hV.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have he₂ := hv.swept_correction hg ht (preceding_measurable _ _ _ _ l)
    (preceding_cover hc hw ht hs l)
  have hh (i : waveGroup F.a H₀ (meshWidth 0 N) s l) :=
    corrected_reference (sys.speed s ht (la i)) (he l i) he₁ he₂
  exact ⟨(hh ⟨l,(group_equivalence hc hw.1 _ _).refl l⟩).1,fun i => (hh i).2⟩

end Glass
