import Paper.Sections.TrialSlice
import Paper.Sections.CompatFlux

/-! §9.3. The identity inside the open strip uses no extension
of the physical time interval. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V J : ℝ} {p : State} {U : Path} {ι : Type} [Fintype ι]
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

def transportFlux (γ : ℝ) (Z : GasMatrix) (q c : ι → ℝ) (R : ι → GasMatrix) : State :=
  ∑ l, q l • fderiv ℝ (fun M => flux γ (stateMatrixInverse γ M) + c l • stateMatrixInverse γ M)
    Z (Z * R l)

def trialDefect (γ : ℝ) (U : Path) (q : ℝ → ι → ℝ → ℝ) (c : ℝ → ι → ℝ)
    (R : ℝ → ι → GasMatrix) (z : ℝ × ℝ) : State :=
  let Z := trialZ γ U z.1 z.2
  fderiv ℝ (stateMatrixInverse γ) Z (compatError (trialZ γ U) (trialPhi q c R) z.1 z.2 * Z) -
    transportFlux γ Z (fun i => q z.1 i z.2) (c z.1) (R z.1)

theorem trial_point_defect (hg : 1 < γ) (sys : TrialSystem γ H V J p U A q c R)
    {t x : ℝ} (ht : t ∈ Ioo 0 H) (hd : DifferentiableAt ℝ (fun s => trialZ γ U s x) t)
    (i : Fin 3) :
    deriv (fun s => U s x i) t - deriv (fun y => flux γ (U t y) i) x =
      trialDefect γ U q c R (t,x) i := by
  let Z := trialZ γ U
  have ht' := Ioo_subset_Icc_self ht
  have hh : Z t x 0 0 ≠ 0 := (Real.exp_pos _).ne'
  have hw : Z t x 2 2 ≠ 0 := (Real.exp_pos _).ne'
  have h := compat_flux (Z := Z) (Φ := trialPhi q c R) hg (fun l => q t l x) (c t) (R t)
    (gasMatrix_isUnit _ _ _ _) hh hw hd (sys.spatial t ht' x) rfl
  have he : (fun s => stateMatrixInverse γ (Z s x)) =ᶠ[𝓝 t] fun s => U s x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact stateMatrixInverse_left hg (sys.physical s (Ioo_subset_Icc_self hs) x)
  have he' (y) : stateMatrixInverse γ (Z t y) = U t y :=
    stateMatrixInverse_left hg (sys.physical t ht' y)
  rw [he.deriv_eq] at h
  simp_rw [he'] at h
  have hDi : DifferentiableAt ℝ (fun s => stateMatrixInverse γ (Z s x)) t :=
    ((stateMatrixInverse_smooth γ hh hw).differentiableAt (by simp)).comp (f := fun s => Z s x) t hd
  have hdU : DifferentiableAt ℝ (fun s => U s x) t := hDi.congr_of_eventuallyEq he.symm
  have hdF := (trial_flux_contDiff hg sys ht').differentiable one_ne_zero x
  let l : State →L[ℝ] ℝ := EuclideanSpace.proj i
  have h1 : deriv (fun s => U s x i) t = l (deriv (fun s => U s x) t) :=
    (l.hasFDerivAt.comp_hasDerivAt t hdU.hasDerivAt).deriv
  have h2 : deriv (fun y => flux γ (U t y) i) x = l (deriv (fun y => flux γ (U t y)) x) :=
    (l.hasFDerivAt.comp_hasDerivAt x hdF.hasDerivAt).deriv
  rw [h1,h2,← map_sub,h]
  rfl

end Glass
