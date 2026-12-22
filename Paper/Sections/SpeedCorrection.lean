import Paper.Sections.SpeedBandClose
import Paper.Sections.VelocityGap
import Paper.Sections.Speed

/-! §8.1–2. In the velocity formula the transverse logarithmic change
uses only d and k generators. It is bounded on any preceding region by
the total label mass. Group masses are recovered from the densities. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] {γ H V J t : ℝ} {p : State} {U : Path}
    {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}

/-- In the signed log pressure coordinate d has rate −1, k has rate 0
and a has rate 1. This test does not use the sign of the trial velocity. -/
def transverseLabels (γ : ℝ) (R : ι → GasMatrix) :=
  Finset.univ.filter fun i => columnQ γ (R i) ≤ 0

theorem TrialSystem.transverse_iff (sys : TrialSystem γ H V J p U A q c R)
    (hg : 1 < γ) (ht : t ∈ Icc 0 H) (i : ι) :
    i ∈ transverseLabels γ (R t) ↔
      R t i = gasGenerator γ 0 (-1) 0 ∨
      ∃ m ∈ Icc (0:ℝ) (2*V), R t i = shockField γ 1 m := by
  have hk : columnQ γ (gasGenerator γ 0 (-1) 0) = 0 := columnQ_eq hg rfl
  have hd (ε m : ℝ) : columnQ γ (shockField γ ε m) = -ε := columnQ_eq hg rfl
  simp only [transverseLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    rcases sys.label t ht i with ⟨he,_⟩|⟨ε,hε,m,hm,he⟩
    · exact Or.inl he
    rcases hε with rfl | rfl
    · rw [he,hd] at h
      norm_num at h
    · exact Or.inr ⟨m,hm,he⟩
  · rintro (he|⟨m,_,he⟩)
    · rw [he,hk]
    · rw [he,hd]
      norm_num

theorem TrialSystem.speed_label (sys : TrialSystem γ H V J p U A q c R)
    (ht : t ∈ Icc 0 H) (i : ι) : SpeedLabel γ V (R t i) := by
  rcases sys.label t ht i with ⟨he,_⟩|⟨ε,hε,m,hm,he⟩
  · exact Or.inl he
  exact Or.inr ⟨-ε, by rcases hε with rfl | rfl <;> simp, m, hm, by simpa using he⟩

theorem TrialSystem.submass (sys : TrialSystem γ H V J p U A q c R)
    (ht : t ∈ Icc 0 H) (I : Finset ι) :
    (∑ i ∈ I, ∫ x, q t i x) ∈ Icc (0:ℝ) (2*V) := by
  have hn (i : ι) : 0 ≤ ∫ x, q t i x := integral_nonneg (sys.density t ht i).2.1
  exact ⟨Finset.sum_nonneg fun i _ => hn i,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ => hn i)).trans (sys.mass t ht)⟩

def speedCorrection (γ : ℝ) (q : ι → ℝ → ℝ) (R : ι → GasMatrix) (S : Set ℝ) :=
  ∫ x in S, ∑ i ∈ transverseLabels γ R, q i x * soundRate γ (R i)

theorem TrialSystem.correction_bound (sys : TrialSystem γ H V J p U A q c R)
    (hg : 1 < γ) (hs : 2*V ≤ 1/2) (ht : t ∈ Icc 0 H) (S : Set ℝ) :
    |speedCorrection γ (q t) (R t) S| ≤ 2*V := by
  unfold speedCorrection
  rw [integral_finsetSum _ (fun i _ => ((sys.density t ht i).2.2.mul_const _).integrableOn)]
  simp_rw [integral_mul_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (sys.submass ht (transverseLabels γ (R t))).2)
  refine Finset.sum_le_sum fun i _ => ?_
  have hn := (sys.density t ht i).2.1
  have h : 0 ≤ ∫ x in S, q t i x := integral_nonneg hn
  rw [abs_mul,abs_of_nonneg h]
  exact (mul_le_of_le_one_right h (sound_bound hg hs (sys.speed_label ht i))).trans
    (setIntegral_le_integral (sys.density t ht i).2.2 (Eventually.of_forall hn))

/-- The extra envelope [a,b] adds exactly its transverse change. The
half-open convention permits adjacent intervals to share an endpoint. -/
theorem TrialSystem.correction_add (sys : TrialSystem γ H V J p U A q c R)
    (ht : t ∈ Icc 0 H) {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hs : Disjoint S (Ioc a b)) :
    speedCorrection γ (q t) (R t) (S ∪ Ioc a b) - speedCorrection γ (q t) (R t) S =
      ∫ x in a..b, ∑ i ∈ transverseLabels γ (R t), q t i x * soundRate γ (R t i) := by
  have hi : Integrable (fun x => ∑ i ∈ transverseLabels γ (R t), q t i x * soundRate γ (R t i)) :=
    integrable_finsetSum _ (fun i _ => (sys.density t ht i).2.2.mul_const _)
  rw [speedCorrection,speedCorrection,setIntegral_union hs measurableSet_Ioc hi.integrableOn
    hi.integrableOn,add_sub_cancel_left,intervalIntegral.integral_of_le hab]

/-- Signed speed in (8.1), with σ = −ε and x the evaluation point.
For ordinary d use the empty group, even when its own mass is positive. -/
def trialVelocity (γ σ : ℝ) (u : State) (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (I : Finset ι) (S : Set ℝ) :=
  σ * waveModulus γ σ u (∑ i ∈ I, ∫ x, q i x)
    (if σ = 1 then speedCorrection γ q R S else 0)

theorem trialVelocity_d (γ : ℝ) (u : State) (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (I : Finset ι) (S : Set ℝ) :
    trialVelocity γ (-1) u q R I S =
      -acousticC γ (log (pressure γ u)) (entropy γ u) * chi γ (-(∑ i ∈ I, ∫ x, q i x)) := by
  norm_num [trialVelocity,waveModulus]

theorem trialVelocity_ordinary (γ : ℝ) (u : State) (q : ι → ℝ → ℝ) (R : ι → GasMatrix)
    (S : Set ℝ) :
    trialVelocity γ (-1) u q R ∅ S =
      -acousticC γ (log (pressure γ u)) (entropy γ u) := by
  simp [trialVelocity_d]

/-- Close the strict bands uniformly in the preceding set and the group. -/
theorem trial_corrected_speed (hg : 1 < γ) (hp : Physical γ p)
    (hn : acousticC γ (log (pressure γ p)) (entropy γ p) = 1) (hH : 0 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}, TrialSystem γ H V J p U A q c R →
    ∀ t ∈ Icc 0 H, ∀ x σ : ℝ, (σ = -1 ∨ σ = 1) → ∀ I : Finset ι, ∀ S : Set ℝ,
      |trialVelocity γ σ (U t x) (q t) (R t) I S - σ| < 1/2 := by
  obtain ⟨δ,hδ,h⟩ := trial_speed_band (J := J) hg hp hn hH
  refine ⟨min δ (1/4), by positivity, ?_⟩
  intro V hv ι inst U A q c R sys t ht x σ hσ I S
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hv.2
  have he : |if σ = 1 then speedCorrection γ (q t) (R t) S else 0| ≤ 2*V := by
    split
    · exact sys.correction_bound hg (by linarith only [h₂]) ht S
    · rw [abs_zero]
      linarith only [hv.1]
  simpa only [trialVelocity, waveModulus, mul_assoc] using
    h V ⟨hv.1,h₁⟩ sys t ht x _ _ σ (sys.submass ht I) he hσ

/-- On any time prefix where the motion law holds, the derivative
lies in the corresponding band used for transverse estimates. -/
theorem corrected_prefix {σ T : ℝ} {X : ℝ → ℝ} (hσ : σ = -1 ∨ σ = 1) (ht : T ≤ H)
    (hb : ∀ t ∈ Icc 0 H, ∀ x σ : ℝ, (σ = -1 ∨ σ = 1) →
      ∀ I : Finset ι, ∀ S : Set ℝ, |trialVelocity γ σ (U t x) (q t) (R t) I S - σ| < 1/2)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ x I S,
      HasDerivAt X (trialVelocity γ σ (U t x) (q t) (R t) I S) t) :
    InSpeedBand T (if σ = 1 then .a else .d) X := by
  filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with t hdt hm
  obtain ⟨x,I,S,he⟩ := hdt
  refine ⟨_,?_,he⟩
  obtain ⟨hl,hu⟩ := abs_lt.mp (hb t (Icc_subset_Icc_right ht hm) x σ hσ I S)
  rcases hσ with rfl | rfl
  · norm_num [SpeedBand.range]
    constructor <;> linarith only [hl,hu]
  · norm_num [SpeedBand.range]
    constructor <;> linarith only [hl,hu]

end Glass

