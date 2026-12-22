import Paper.Sections.Interaction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! §8, pp. 11–12. From a.e. speed inequalities to the secant condition
used by the translated-density and interaction estimates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace Glass

variable {X Y u v : ℝ → ℝ} {H g : ℝ} {K L : ℝ≥0}

/-- An a.e. one-sided speed difference gives the same lower bound on every
secant, even when a trajectory is only Lipschitz and has corners. -/
theorem secant_of_ae_speed (hX : LipschitzOnWith K X (Icc 0 H))
    (hY : LipschitzOnWith L Y (Icc 0 H))
    (h : ∀ᵐ x ∂volume.restrict (Icc 0 H),
      ∃ a b : ℝ, HasDerivAt X a x ∧ HasDerivAt Y b x ∧ g ≤ a-b)
    (s : ℝ) (hs : s ∈ Icc 0 H) (t : ℝ) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
    g*(t-s) ≤ (X t-Y t) - (X s-Y s) := by
  have hsub : Icc s t ⊆ Icc 0 H := Icc_subset_Icc hs.1 ht.2
  have hsub' : uIcc s t ⊆ Icc 0 H := by rwa [uIcc_of_le hst]
  have hF := (hX.mono hsub').absolutelyContinuousOnInterval.sub
    (hY.mono hsub').absolutelyContinuousOnInterval
  have hd : (fun _ => g) ≤ᵐ[volume.restrict (Icc s t)] deriv (X-Y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h] with x hx
    obtain ⟨a,b,ha,hb,hg⟩ := hx
    rw [(ha.sub hb).deriv]
    exact hg
  have hi := intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const
    hF.intervalIntegrable_deriv hd
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, hF.integral_deriv_eq_sub] at hi
  exact hi

/-- The orientation is selected once on the entire interval. -/
theorem gap_of_ae_speed (hX : LipschitzOnWith K X (Icc 0 H))
    (hY : LipschitzOnWith L Y (Icc 0 H))
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 H), HasDerivAt X (u t) t)
    (hv : ∀ᵐ t ∂volume.restrict (Icc 0 H), HasDerivAt Y (v t) t)
    (h : (∀ᵐ t ∂volume.restrict (Icc 0 H), g ≤ u t - v t) ∨
      (∀ᵐ t ∂volume.restrict (Icc 0 H), g ≤ v t - u t)) :
    TransverseGap H g X Y := by
  rcases h with h | h
  · left
    apply secant_of_ae_speed hX hY
    filter_upwards [hu, hv, h] with t h₁ h₂ h₃
    exact ⟨_,_,h₁,h₂,h₃⟩
  · right
    apply secant_of_ae_speed hY hX
    filter_upwards [hu, hv, h] with t h₁ h₂ h₃
    exact ⟨_,_,h₂,h₁,h₃⟩

/-- In reverse time the a family moves right, k is stationary and d moves left. -/
inductive SpeedBand
  | a
  | k
  | d

def SpeedBand.range : SpeedBand → Set ℝ
  | .a => Icc (1/2) 2
  | .k => {0}
  | .d => Icc (-2) (-1/2)

/-- The closed bands are slightly wider than the open acoustic bands on p. 11. -/
theorem SpeedBand.acoustic {ε c : ℝ} (he : ε = -1 ∨ ε = 1) (hc : |c+ε| < 1/2) :
    (ε = -1 ∧ c ∈ SpeedBand.a.range) ∨ (ε = 1 ∧ c ∈ SpeedBand.d.range) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hc
  rcases he with rfl | rfl
  · exact Or.inl ⟨rfl, by constructor <;> linarith⟩
  · exact Or.inr ⟨rfl, by constructor <;> linarith⟩

theorem SpeedBand.separation {i j : SpeedBand} (hne : i ≠ j) :
    (∀ x ∈ i.range, ∀ y ∈ j.range, (1:ℝ)/2 ≤ x-y) ∨
    (∀ x ∈ i.range, ∀ y ∈ j.range, (1:ℝ)/2 ≤ y-x) := by
  cases i <;> cases j <;> try exact (hne rfl).elim
  all_goals simp only [SpeedBand.range, mem_Icc, mem_singleton_iff]
  all_goals first | (left; intro x hx y hy; linarith) | (right; intro x hx y hy; linarith)

def InSpeedBand (H : ℝ) (i : SpeedBand) (X : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ u ∈ i.range, HasDerivAt X u t

theorem stationary_speed (H c : ℝ) : InSpeedBand H .k (fun _ => c) :=
  Eventually.of_forall (fun t => ⟨0, rfl, hasDerivAt_const t c⟩)

theorem gap_of_bands {i j : SpeedBand} (hne : i ≠ j)
    (hX : LipschitzOnWith K X (Icc 0 H)) (hY : LipschitzOnWith L Y (Icc 0 H))
    (hu : InSpeedBand H i X) (hv : InSpeedBand H j Y) :
    TransverseGap H (1/2) X Y := by
  rcases SpeedBand.separation hne with h | h
  · left
    apply secant_of_ae_speed hX hY
    filter_upwards [hu,hv] with t ht ht'
    obtain ⟨a,ha,hd⟩ := ht
    obtain ⟨b,hb,hd'⟩ := ht'
    exact ⟨_,_,hd,hd',h a ha b hb⟩
  · right
    apply secant_of_ae_speed hY hX
    filter_upwards [hu,hv] with t ht ht'
    obtain ⟨a,ha,hd⟩ := ht
    obtain ⟨b,hb,hd'⟩ := ht'
    exact ⟨_,_,hd',hd,h a ha b hb⟩


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Equation (8.3) with the trial upper bound and the speed bands of §8.1. -/
theorem transverse_from_bands {i j : SpeedBand} (hne : i ≠ j) {X m φ : ι → ℝ → ℝ}
    {M : ι → ℝ} {V : ℝ} {A : ι → ℝ≥0} (hH : 0 ≤ H)
    (hY : LipschitzOnWith L Y (Icc 0 H)) (hv : InSpeedBand H i Y)
    (hX : ∀ l, LipschitzOnWith (A l) (X l) (Icc 0 H))
    (hu : ∀ l, InSpeedBand H j (X l))
    (hc : ∀ l, Continuous (φ l)) (hn : ∀ l x, 0 ≤ φ l x)
    (hprob : ∀ l, (∫ x, φ l x) = 1)
    (hm : ∀ l, ContinuousOn (m l) (Icc 0 H))
    (hM : ∀ l, 0 ≤ M l) (hbound : ∀ l, ∀ t ∈ Icc 0 H, m l t ≤ M l)
    (hV : ∑ l, M l ≤ 2*V) (z : ℝ) :
    (∫ t in Icc 0 H, bandDensity X m φ t (Y t + z)) ≤ 4*V := by
  have h := transverse_bootstrap hH (by norm_num : (0:ℝ) < 1/2) hY.continuousOn
    (fun l => (hX l).continuousOn) (fun l => gap_of_bands hne hY (hX l) hv (hu l))
    hc hn hprob hm hM hbound hV z
  norm_num at h
  exact h

/-- The interaction part of (8.2) for distinct speed bands. -/
theorem interaction_from_bands {i j : SpeedBand} (hne : i ≠ j)
    {X m φ : ι → ℝ → ℝ} {Y p ψ : κ → ℝ → ℝ}
    {M : ι → ℝ} {P : κ → ℝ} {A : ι → ℝ≥0} {B : κ → ℝ≥0} (hH : 0 ≤ H)
    (hX : ∀ l, LipschitzOnWith (A l) (X l) (Icc 0 H))
    (hY : ∀ k, LipschitzOnWith (B k) (Y k) (Icc 0 H))
    (hu : ∀ l, InSpeedBand H i (X l)) (hv : ∀ k, InSpeedBand H j (Y k))
    (hm : ∀ l, ContinuousOn (m l) (Icc 0 H))
    (hp : ∀ k, ContinuousOn (p k) (Icc 0 H))
    (hM : ∀ l, 0 ≤ M l) (hP : ∀ k, 0 ≤ P k)
    (hb : ∀ l, ∀ t ∈ Icc 0 H, m l t ≤ M l)
    (hb' : ∀ k, ∀ t ∈ Icc 0 H, p k t ∈ Icc 0 (P k))
    (hc : ∀ l, Continuous (φ l)) (hk : ∀ l, HasCompactSupport (φ l))
    (hn : ∀ l x, 0 ≤ φ l x) (hprob : ∀ l, (∫ x, φ l x) = 1)
    (hc' : ∀ k, Continuous (ψ k)) (hn' : ∀ k x, 0 ≤ ψ k x)
    (hprob' : ∀ k, (∫ x, ψ k x) = 1)
    {V : ℝ} (hi : ∑ l, M l ≤ 2*V) (hj : ∑ k, P k ≤ 2*V) :
    (∫ t in Icc 0 H, ∫ x, bandDensity X m φ t x * bandDensity Y p ψ t x) ≤ 8*V^2 := by
  have h := interaction_quadratic hH (by norm_num : (0:ℝ) < 1/2)
    (fun l => (hX l).continuousOn) (fun k => (hY k).continuousOn)
    hm hp hM hP hb hb' hc hk hn hprob hc' hn' hprob'
    (fun l k => gap_of_bands hne (hX l) (hY k) (hu l) (hv k)) hi hj
  norm_num at h
  exact h


/-- Ordinary d centres launched at time τ move at speed −1 before launch in the
extension. Their density is identically zero there. -/
def launchD (τ : ℝ) (X : ℝ → ℝ) (t : ℝ) := X (max t τ) + (max t τ - t)

def launchMass (τ : ℝ) (m : ℝ → ℝ) : ℝ → ℝ := (Ici τ).indicator m

theorem launchD_before {t τ : ℝ} (ht : t ≤ τ) (X : ℝ → ℝ) :
    launchD τ X t = X τ + (τ-t) := by rw [launchD, max_eq_right ht]

theorem launchD_after {t τ : ℝ} (ht : τ ≤ t) (X : ℝ → ℝ) :
    launchD τ X t = X t := by rw [launchD, max_eq_left ht, sub_self, add_zero]

theorem launchD_lipschitz {τ : ℝ} (ht : τ ≤ H) (hX : LipschitzOnWith K X (Icc τ H)) :
    LipschitzOnWith (K+(1+1)) (launchD τ X) (Icc 0 H) := by
  have hmax : LipschitzOnWith 1 (fun t : ℝ => max t τ) (Icc 0 H) :=
    (LipschitzWith.id.max_const τ).lipschitzOnWith
  have hmap : MapsTo (fun t : ℝ => max t τ) (Icc 0 H) (Icc τ H) :=
    fun t h => ⟨le_max_right _ _, max_le h.2 ht⟩
  have h := hX.comp hmax hmap
  rw [mul_one] at h
  exact h.add (hmax.sub LipschitzWith.id.lipschitzOnWith)

theorem launchD_speed {τ : ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Icc τ H), ∃ u ∈ SpeedBand.d.range, HasDerivAt X u t) :
    InSpeedBand H .d (launchD τ X) := by
  have h' := (ae_restrict_iff' measurableSet_Icc).mp h
  have he := Measure.ae_ne (volume : Measure ℝ) τ
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [h',he] with t hvel ht ht'
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · refine ⟨-1, by constructor <;> norm_num, ?_⟩
    apply (((hasDerivAt_id' t).const_sub τ).const_add (X τ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hlt] with y hy
    exact launchD_before hy.le X
  · obtain ⟨u,hu,hd⟩ := hvel ⟨hgt.le,ht'.2⟩
    refine ⟨u,hu,hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hgt] with y hy
    exact launchD_after hy.le X

theorem launchMass_amount {τ M : ℝ} {m : ℝ → ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc τ H, m t ∈ Icc 0 M) :
    ∀ t ∈ Icc 0 H, launchMass τ m t ∈ Icc 0 M := by
  intro t ht
  by_cases h : τ ≤ t
  · rw [launchMass, indicator_of_mem (mem_Ici.mpr h)]
    exact hb t ⟨h,ht.2⟩
  · rw [launchMass, indicator_of_notMem (mt mem_Ici.mp h)]
    exact ⟨le_rfl,hM⟩

/-- Continuity across launch uses the zero initial mass of §8.4. -/
theorem launchMass_continuous {τ : ℝ} {m : ℝ → ℝ} (ht : τ ≤ H)
    (hm : ContinuousOn m (Icc τ H)) (hzero : m τ = 0) :
    ContinuousOn (launchMass τ m) (Icc 0 H) := by
  have he : launchMass τ m = m ∘ (fun t => max t τ) := by
    funext t
    rcases le_or_gt τ t with h | h
    · rw [launchMass, indicator_of_mem (mem_Ici.mpr h), Function.comp_apply, max_eq_left h]
    · rw [launchMass, indicator_of_notMem (mt mem_Ici.mp h.not_ge), Function.comp_apply,
        max_eq_right h.le, hzero]
  rw [he]
  exact hm.comp (continuous_id.max continuous_const).continuousOn
    (fun t h => ⟨le_max_right _ _, max_le h.2 ht⟩)

/-- This identity holds also for a jump in mass at launch. -/
theorem launch_density {τ : ℝ} (m X φ : ℝ → ℝ) (t x : ℝ) :
    launchMass τ m t * φ (x-launchD τ X t) =
      (Ici τ).indicator (fun s => m s * φ (x-X s)) t := by
  by_cases h : τ ≤ t
  · rw [launchMass, indicator_of_mem (mem_Ici.mpr h), indicator_of_mem (mem_Ici.mpr h),
      launchD_after h]
  · rw [launchMass, indicator_of_notMem (mt mem_Ici.mp h),
      indicator_of_notMem (mt mem_Ici.mp h), zero_mul]

end Glass

