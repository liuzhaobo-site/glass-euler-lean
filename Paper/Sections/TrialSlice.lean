import Paper.Sections.TrialEntropyWeak
import Paper.Sections.StateInverse
import Paper.Sections.RelativeFlux

/-! Conservation variables and flux on temporal and spatial slices.
The inversion is used only on the actual compact matrix image. -/
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V J : ℝ} {p : State} {U : Path} {ι : Type} [Fintype ι]
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

theorem state_inverse_ac {u : Profile} {a b : ℝ} (hg : 1 < γ)
    (hp : ∀ t ∈ uIcc a b, Physical γ (u t))
    (ha : AbsolutelyContinuousOnInterval (fun t => stateMatrix γ (u t)) a b) :
    AbsolutelyContinuousOnInterval u a b := by
  let Z := fun t => stateMatrix γ (u t)
  have hl : LocallyLipschitzOn (Z '' uIcc a b) (stateMatrixInverse γ) := by
    rintro _ ⟨t,_,rfl⟩
    have hh : Z t 0 0 ≠ 0 := (Real.exp_pos _).ne'
    have hw : Z t 2 2 ≠ 0 := (Real.exp_pos _).ne'
    have hd : ContDiffAt ℝ 1 (stateMatrixInverse γ) (Z t) :=
      (stateMatrixInverse_smooth γ hh hw).of_le (by simp)
    obtain ⟨K,s,hs,h⟩ := hd.exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn ha.continuousOn)
  exact (hK.comp_absolutelyContinuousOnInterval (mapsTo_image Z _) ha).congr
    (fun t ht => stateMatrixInverse_left hg (hp t ht))

theorem trial_flux_contDiff (hg : 1 < γ)
    (sys : TrialSystem γ H V J p U A q c R) {t : ℝ} (ht : t ∈ Icc 0 H) :
    ContDiff ℝ 1 (fun x => flux γ (U t x)) := by
  let Z := trialZ γ U t
  have hZ : ContDiff ℝ 1 Z := by
    have hd := sys.spatial t ht
    have hc : Continuous Z := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt,?_⟩
    have he : deriv Z = fun x => Z x * mixR (fun i => q t i x) (R t) :=
      funext fun x => (hd x).deriv
    rw [he]
    exact hc.mul (continuous_finsetSum _ (fun i _ =>
      (sys.density t ht i).1.smul continuous_const))
  have he : U t = stateMatrixInverse γ ∘ Z :=
    funext fun x => (stateMatrixInverse_left hg (sys.physical t ht x)).symm
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hu : ContDiffAt ℝ 1 (U t) x := by
    rw [he]
    have hh : Z x 0 0 ≠ 0 := (Real.exp_pos _).ne'
    have hw : Z x 2 2 ≠ 0 := (Real.exp_pos _).ne'
    exact ((stateMatrixInverse_smooth γ hh hw).of_le (by simp)).comp x hZ.contDiffAt
  have hf := (flux_smooth γ).contDiffAt ((physical_open hg).mem_nhds (sys.physical t ht x))
  exact (hf.of_le (by simp)).comp x hu

end Glass
