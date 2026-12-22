import Paper.Sections.CompatEntropy
import Paper.Sections.VerticalEntropy
import Paper.Sections.TrialSystem

/-! (9.5) to the entropy residual. The trajectory needs no time derivative
at exceptional times. Positivity of the diagonal holds on the whole slice. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

def trialZ (γ : ℝ) (U : Path) (t x : ℝ) := stateMatrix γ (U t x)

variable {ι : Type} [Fintype ι]
def trialPhi (q : ℝ → ι → ℝ → ℝ) (c : ℝ → ι → ℝ)
    (R : ℝ → ι → GasMatrix) (t x : ℝ) := mixPhi (fun i => q t i x) (c t) (R t)

variable {γ H V J : ℝ} {p : State} {U : Path}
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

theorem trial_entropy_ac {x : ℝ}
    (ha : AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H) :
    AbsolutelyContinuousOnInterval (fun t => entropy γ (U t x)) 0 H := by
  let ev : GasMatrix →L[ℝ] ℝ :=
    { toFun := fun M => M 2 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.matrix_elem 2 2 }
  let f := fun t => exp (entropy γ (U t x))
  have heq : f = ev ∘ (fun t => trialZ γ U t x) := by
    funext t
    change exp (entropy γ (U t x)) = stateMatrix γ (U t x) 2 2
    rfl
  have hf : AbsolutelyContinuousOnInterval f 0 H := by
    rw [heq]
    exact ev.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have hk := isCompact_uIcc.image_of_continuousOn hf.continuousOn
  have hs : f '' uIcc 0 H ⊆ Ioi 0 := image_subset_iff.mpr fun _ _ => exp_pos _
  have hl : ContDiffOn ℝ 1 log (Ioi 0) := contDiffOn_id.log (fun _ h => ne_of_gt h)
  obtain ⟨C,hC⟩ := ((hl.locallyLipschitzOn (convex_Ioi _)).mono hs).exists_lipschitzOnWith_of_compact hk
  simpa only [Function.comp_def,f,log_exp] using
    hC.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hf

def TrialSigns (γ : ℝ) (c : ℝ → ι → ℝ) (R : ℝ → ι → GasMatrix) (H : ℝ) :=
  ∀ t ∈ Icc 0 H, ∀ i, c t i = 0 ∨ ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ 0 ≤ σ*c t i ∧
    ∃ m ∈ Icc (0:ℝ) (1/2), R t i = shockField γ (-σ) m

theorem trial_entropy_weak (hg : 1 < γ) (hH : 0 ≤ H)
    (sys : TrialSystem γ H V J p U A q c R) (hs : TrialSigns γ c R H)
    (ha : ∀ᵐ x ∂dx 1, AbsolutelyContinuousOnInterval (fun t => trialZ γ U t x) 0 H)
    (hi : IntegrableOn (fun z => entropy γ (U z.1 z.2)) (strip 1 H))
    (he : IntegrableOn (fun z => ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖) (strip 1 H))
    {φ : Test} {B : ℝ} (hp : IsTest 1 H φ) (hn : ∀ z, 0 ≤ φ z) (hb : ∀ z, φ z ≤ B) :
    -(B*(∫ z in strip 1 H, ‖compatError (trialZ γ U) (trialPhi q c R) z.1 z.2‖)) ≤
      weak 1 H U (entropy γ) (fun _ => 0) φ := by
  refine vertical_entropy hH hp hn hb hi he (ha.mono fun _ h => trial_entropy_ac h) ?_
  filter_upwards [ha] with x hx
  unfold dx
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hx.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hd
  have ht' := Ioo_subset_Icc_self ht
  exact ⟨(compat_entropy_le (Z := trialZ γ U) (U := U) (x := x) (Φ := trialPhi q c R)
    hg (Eventually.of_forall fun _ => rfl) (hd (by rwa [uIcc_of_le hH]))
    (fun i => q t i x) (c t) (R t) rfl (fun i => (sys.density t ht' i).2.1 x)
    (hs t ht')).2,norm_nonneg _⟩

end Glass
