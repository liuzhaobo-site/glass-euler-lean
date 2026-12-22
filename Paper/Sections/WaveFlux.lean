import Paper.Sections.WaveDensity
import Paper.Sections.FrozenLip
import Paper.Sections.TransportEstimate

/-! §9.3. Rewrite the class contribution as an integral over the full
envelope, including envelopes crossing a boundary of the physical strip. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

def waveFlux (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (t : ℝ) (ψ : Test)
    (i : Fin L) (x : ℝ) :=
  (F.a.labelDensity t x i * ψ (t,x)) •
    frozenTerm γ (trialZ γ F.U t x) (F.R t (la i)) (F.v t (la i))

theorem wave_flux_continuous {p : State} (hg : 1 < γ) (hv : F.Valid γ p c b)
    (ht : t ∈ Icc 0 H) {ψ : Test} (hψ : UnitTest 1 H ψ) (i : Fin L) :
    Continuous (waveFlux γ F t ψ i) := by
  have hc : Continuous (fun x => ψ (t,x)) :=
    hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hz : Continuous (trialZ γ F.U t) := continuous_iff_continuousAt.mpr fun x =>
    (hv.motion.spatial t ht x).continuousAt
  refine ((F.a.label_spec ht i).1.mul hc).smul ?_
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have he := frozenTerm_smooth hg (x := (trialZ γ F.U t x,F.R t (la i),F.v t (la i)))
    (exp_pos _).ne' (exp_pos _).ne'
  exact he.continuousAt.comp (f := fun y => (trialZ γ F.U t y,F.R t (la i),F.v t (la i)))
    (hz.continuousAt.prodMk continuousAt_const)

theorem wave_flux_interval {p : State} (hg : 1 < γ) (hv : F.Valid γ p c b)
    (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16)) (ht : t ∈ Icc 0 H)
    (hs : SharedSpeed F.a H₀ w) (hφ : IsLeafKernel φ)
    (hf : ∀ i, F.a.φ i = leafShape φ (w^5)) (l : Fin L)
    {ψ : Test} (hψ : UnitTest 1 H ψ) :
    let I := waveGroup F.a H₀ w t l
    (∑ i : I, ∫ x in Ioo (0:ℝ) 1, waveFlux γ F t ψ i x) =
      ∫ x in waveLeft F.a H₀ w t l..waveRight F.a H₀ w t l,
        ∑ i : I, waveFlux γ F t ψ i x := by
  intro I
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (wave_flux_continuous hg hv ht hψ i.val).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hab := sub_nonneg.mp (wave_width hc hw ht hs l).1
  rw [intervalIntegral.integral_of_le hab]
  have he (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : ψ (t,x) = 0 := by
    by_contra h
    exact hx (hψ.1.2.2 (subset_tsupport ψ h)).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [waveFlux,he x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [waveFlux,wave_support hc hw.1 hφ hf i hx])]

end Glass
