import Paper.Sections.ReconstructedDrift
import Paper.Sections.EntropyMean
import Paper.Sections.EntropyAnchor
import Paper.Sections.StationarySlice

/-! (8.7) from the trial equations, mass bounds and speed bands. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] {γ H V J : ℝ} {p : State} {U : Path}
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

/-- No pointwise size or BV estimates on U. -/
structure TrialSystem (γ H V J : ℝ) (p : State) (U : Path)
    (A : ℝ → GasMatrix) (q : ℝ → ι → ℝ → ℝ) (c : ℝ → ι → ℝ)
    (R : ℝ → ι → GasMatrix) : Prop where
  physical : ∀ t ∈ Icc 0 H, ∀ x, Physical γ (U t x)
  density : ∀ t ∈ Icc 0 H, ∀ i, Continuous (q t i) ∧ (∀ x, 0 ≤ q t i x) ∧ Integrable (q t i)
  speed : ∀ t ∈ Icc 0 H, ∀ i, |c t i| ≤ 2
  label : ∀ t ∈ Icc 0 H, ∀ i, (R t i = gasGenerator γ 0 (-1) 0 ∧ c t i = 0) ∨
    ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧ ∃ m ∈ Icc (0:ℝ) (2*V), R t i = shockField γ ε m
  mass : ∀ t ∈ Icc 0 H, (∑ i, ∫ x, q t i x) ≤ 2*V
  stationary : ∀ t ∈ Icc 0 H,
    (∑ i, if R t i = gasGenerator γ 0 (-1) 0 then ∫ x, q t i x else 0) ≤ J*V^3
  mean : ∀ t ∈ Icc 0 H, (∫ x in Ioo (0:ℝ) 1, stateMatrix γ (U t x)) = A t
  start : A 0 = stateMatrix γ p
  ac : AbsolutelyContinuousOnInterval A 0 H
  evolution : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t =
    -(∫ x in (0:ℝ)..1, stateMatrix γ (U t x) * mixPhi (fun i => q t i x) (c t) (R t))
  spatial : ∀ t ∈ Icc 0 H, ∀ x, HasDerivAt (fun y => stateMatrix γ (U t y))
    (stateMatrix γ (U t x) * mixR (fun i => q t i x) (R t)) x

variable {K : ℝ}

theorem TrialSystem.fields (sys : TrialSystem γ H V J p U A q c R)
    (hs : 2*V ≤ 1/2) (hb : ∀ M, LabelField γ M → ‖M‖ ≤ K)
    (t : ℝ) (ht : t ∈ Icc 0 H) (i : ι) : ‖R t i‖ ≤ K := by
  apply hb
  rcases sys.label t ht i with ⟨e,_⟩|⟨ε,he,m,hm,h⟩
  · exact Or.inl e
  · exact Or.inr ⟨ε,he,m,⟨hm.1,hm.2.trans (by linarith)⟩,h⟩

theorem TrialSystem.drift (sys : TrialSystem γ H V J p U A q c R)
    (hH : 0 ≤ H) (hK : 0 < K) (hv : 0 ≤ V) (hs : 2*V ≤ 1/2)
    (hb : ∀ M, LabelField γ M → ‖M‖ ≤ K) (hk : 2*K*V ≤ 1/2) (ht : 8*H*K*V ≤ 1/2) :
    let P := stateMatrix γ p
    ∀ t ∈ Icc 0 H, ‖A t‖ ≤ 2*‖P‖ ∧ ‖A t-P‖ ≤ 16*H*‖P‖*K*V ∧
    ∀ x, ‖stateMatrix γ (U t x)‖ ≤ 4*‖P‖ ∧ ‖stateMatrix γ (U t x)-A t‖ ≤ 8*‖P‖*K*V ∧
      ‖stateMatrix γ (U t x)-P‖ ≤ (16*H*‖P‖*K + 8*‖P‖*K)*V := by
  exact reconstructed_drift (Z := fun t x => stateMatrix γ (U t x))
    hH hK hv hk ht q c R (fun t h => ⟨fun i => (sys.density t h i).1,
    fun i => (sys.density t h i).2.1,fun i => (sys.density t h i).2.2,sys.speed t h,
    sys.fields hs hb t h,sys.mass t h⟩) sys.ac sys.start sys.evolution sys.spatial sys.mean

theorem TrialSystem.entropy_bound (sys : TrialSystem γ H V J p U A q c R)
    (hg : 1 < γ) (hH : 0 ≤ H) (hK : 0 < K) (hv : 0 ≤ V) (hs : 2*V ≤ 1/2)
    (hb : ∀ M, LabelField γ M → ‖M‖ ≤ K) (hk : 2*K*V ≤ 1/2) (ht : 8*H*K*V ≤ 1/2)
    (he : H*(4*‖stateMatrix γ p‖)*(32*shockCoeff γ)*V^3 ≤ stateMatrix γ p 2 2/2) :
    let P := stateMatrix γ p
    ∀ t ∈ Icc 0 H, ∀ x, |entropy γ (U t x)-entropy γ p| ≤
      (16*shockCoeff γ+J + 2*H*(4*‖P‖)*(32*shockCoeff γ)/P 2 2)*V^3 := by
  intro P
  let Z := fun t x => stateMatrix γ (U t x)
  let F := fun t x => mixPhi (fun i => q t i x) (c t) (R t)
  have htri (t x : ℝ) : ∃ h b s, Z t x = triGroup h b s := ⟨_,_,_,rfl⟩
  have hZ (t) (h : t ∈ Icc 0 H) : Continuous (Z t) :=
    continuous_iff_continuousAt.mpr (fun x => (sys.spatial t h x).continuousAt)
  have hm : ∀ t ∈ Icc 0 H, |A t 2 2-P 2 2| ≤ H*(4*‖P‖)*(32*shockCoeff γ)*V^3 := by
    have := shockCoeff_pos hg
    refine entropy_mean_drift (Z := Z) (Φ := F) hH (by positivity) (by positivity)
      hv sys.ac sys.start sys.evolution ?_
    intro t h
    have hf : Continuous (F t) := continuous_finsetSum _ (fun i _ =>
      (continuous_const.mul (sys.density t h i).1).smul continuous_const)
    refine ⟨hZ t h,hf,fun x => ((sys.drift hH hK hv hs hb hk ht t h).2.2 x).1,htri t,?_⟩
    refine mixPhi_entropy hg (q t) (c t) (R t) (fun i => (sys.density t h i).2.1)
      (fun i => (sys.density t h i).2.2) (sys.speed t h) (sys.mass t h) hs ?_
    exact fun i => (sys.label t h i).imp_left And.right
  intro t h x
  have hl := entropy_mean_log (S₀ := entropy γ p) (P := P) rfl he hm t h
  have ha : A t = ∫ x in (0:ℝ)..1, Z t x := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    exact (sys.mean t h).symm
  have he' := mixR_log_anchor hg (q t) (R t) (fun i => (sys.density t h i).2.1)
    (fun i => (sys.density t h i).2.2) (sys.mass t h) hs
    (fun i => (sys.label t h i).imp_left And.left) (sys.stationary t h)
    (htri t) (fun _ => exp_pos _) (sys.spatial t h) ha hl x
  have e : log (Z t x 2 2) = entropy γ (U t x) := log_exp _
  rw [e] at he'
  rw [add_mul]
  exact he'

end Glass
