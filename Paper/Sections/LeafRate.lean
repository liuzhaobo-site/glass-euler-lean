import Paper.Sections.PositiveBalance
import Paper.Sections.GapTranslate
import Paper.Sections.Refined

/-! §8.2. Recover the coefficient of a signed rate from the raw
allocation density. Division by zero is justified by the density bound. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped NNReal
namespace Glass
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand} {H V K : ℝ}
    (F : TrialBand ι j H) (G : TrialBand κ j₂ H)
    {m J Y φ : ℝ → ℝ} {L : ℝ≥0} {u : ℝ → ℝ → ℝ}

theorem TrialBand.shape_integrable {t : ℝ} (ht : t ∈ Icc 0 H)
    (hc : Continuous φ) (hk : HasCompactSupport φ) (y : ℝ) :
    Integrable (fun x => φ (x-y) * bandDensity F.X F.m F.φ t x) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  apply (F.density_total ht).1.bdd_mul (c := B)
    ((hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
  exact Eventually.of_forall fun x => hB (x-y)

def leafCoefficient (m J : ℝ → ℝ) (t : ℝ) := J t / max (m t) 0

theorem leaf_extract {p g R : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ R) (hb : |g| ≤ p*R) :
    |g / p| ≤ R ∧ g = g / p * p := by
  rcases hp.eq_or_lt with h|h
  · subst p
    have he : g = 0 := abs_nonpos_iff.mp (by simpa using hb)
    simp [he,hr]
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm R]
  exact ⟨hb,(div_mul_cancel₀ _ h.ne').symm⟩

theorem leaf_space_rate {t : ℝ} (ht : t ∈ Icc 0 H) (hK : 0 ≤ K)
    (hc : Continuous φ) (hk : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x)
    (hb : ∀ᵐ x, |u t x| ≤ K * (max (m t) 0 * φ (x-Y t)) *
      (bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)) :
    let J := fun s => ∫ x, u s x
    |leafCoefficient m J t| ≤ K *
      (shapeAverage Y φ (bandDensity F.X F.m F.φ) t +
       shapeAverage Y φ (bandDensity G.X G.m G.φ) t) ∧
    J t = leafCoefficient m J t * max (m t) 0 := by
  intro J
  have hi := F.shape_integrable ht hc hk (Y t)
  have hj := G.shape_integrable ht hc hk (Y t)
  have hr (f : ℝ → ℝ → ℝ) (h : ∀ x, 0 ≤ f t x) : 0 ≤ shapeAverage Y φ f t :=
    integral_nonneg fun x => mul_nonneg (hn _) (h _)
  refine leaf_extract (le_max_right _ _) (mul_nonneg hK
    (add_nonneg (hr _ (F.density_nonneg t ht)) (hr _ (G.density_nonneg t ht)))) ?_
  unfold shapeAverage
  rw [← integral_add hi hj,← integral_const_mul,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (((hi.add hj).const_mul K).const_mul (max (m t) 0))
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs]
  exact hx.trans_eq (by simp only [Pi.add_apply]; ring)

theorem leaf_time_rate (hij : i ≠ j) (hik : i ≠ j₂) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hv : InSpeedBand H i Y)
    (hc : Continuous φ) (hk : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (hp : (∫ x, φ x) = 1)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (hm : ContinuousOn m (Icc 0 H))
    (hu : AEStronglyMeasurable (fun t => ∫ x, u t x) (volume.restrict (Icc 0 H)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, |u t x| ≤ K * (max (m t) 0 * φ (x-Y t)) *
      (bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)) :
    let J := fun s => ∫ x, u s x
    let a := leafCoefficient m J
    (IntegrableOn a (Icc 0 H) ∧ (∫ t in Icc 0 H, |a t|) ≤ 8*K*V) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 H), J t = a t * max (m t) 0 := by
  intro J a
  have h := hb.and (ae_restrict_mem measurableSet_Icc)
  have hd := h.mono fun t ht => leaf_space_rate F G ht.2 hK hc hk hn ht.1
  have ht := right_mem_Icc.mpr hH
  refine ⟨rate_from_bands (M := fun l => runningMass (F.m l) H)
    (P := fun l => runningMass (G.m l) H) hij hik hH hK hy hv hc hk hn hp
    F.lip F.speed F.shape F.nonneg F.prob F.cont (fun l => (F.running ht l).1)
    (fun l s hs => ⟨F.pos l s hs,(F.running ht l).2 s hs⟩) hf
    G.lip G.speed G.shape G.nonneg G.prob G.cont (fun l => (G.running ht l).1)
    (fun l s hs => ⟨G.pos l s hs,(G.running ht l).2 s hs⟩) hg ?_
    (hd.mono fun _ h => h.1),hd.mono fun _ h => h.2⟩
  have hmax : ContinuousOn (fun t => max (m t) 0) (Icc 0 H) :=
    continuous_max.comp_continuousOn (hm.prodMk continuousOn_const)
  exact (hu.aemeasurable.div (hmax.aemeasurable measurableSet_Icc)).aestronglyMeasurable

end Glass
