import AtomCarrier12
import JumpOnly12
import ShockBorel12

/-! The time-sliced test formula implies concentration of the Borel measure
on genuine moving approximate discontinuities, including their two traces. -/
noncomputable section
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ : ℝ} {p : State} {U : Path} {μ : Measure Plane}

theorem AtomicTests.carrier [IsFiniteMeasure μ] {M : ℝ → ℝ → ℝ} {P : Plane → Prop}
    (u : AtomicTests L T μ M) (hμ : ∀ᵐ z ∂μ, z ∈ strip L T)
    {A : Set Plane} (hA : MeasurableSet A)
    (hr : ∀ᵐ t ∂dx T, ∀ x : ℝ, (t,x) ∈ A ↔ M t x ≠ 0)
    (hj : ∀ᵐ t ∂dx T, ∀ x : ℝ, M t x ≠ 0 → P (t,x)) : ∀ᵐ z ∂μ, P z := by
  have hs : MeasurableSet (strip L T) := measurableSet_Ioo.prod measurableSet_Ioo
  have hd : μ (strip L T \ A) = 0 := by
    refine u.null (hs.diff hA) sdiff_subset ?_
    filter_upwards [hr] with t ht
    exact fun x hx => not_ne_iff.mp (mt (ht x).mpr hx.2)
  let R (t : ℝ) := ∀ x : ℝ, (t,x) ∈ A → P (t,x)
  have hg : ∀ᵐ t ∂dx T, R t := by
    filter_upwards [hr,hj] with t h₁ h₂
    exact fun x hx => h₂ x ((h₁ x).mp hx)
  let N := toMeasurable (dx T) {t | ¬ R t}
  have hn : dx T N = 0 := by
    unfold N
    rw [measure_toMeasurable]
    exact ae_iff.mp hg
  have he : μ (strip L T ∩ Prod.fst ⁻¹' N) = 0 := by
    refine u.null (hs.inter ((measurableSet_toMeasurable _ _).preimage measurable_fst))
      inter_subset_left ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with t ht
    exact fun x hx => (ht hx.2).elim
  filter_upwards [hμ,measure_eq_zero_iff_ae_notMem.mp hd,measure_eq_zero_iff_ae_notMem.mp he]
    with z hz ha hb
  have hr' : R z.1 := by
    by_contra h
    exact hb ⟨hz,subset_toMeasurable (dx T) {t | ¬ R t} h⟩
  exact hr' z.2 (by by_contra h; exact ha ⟨hz,h⟩)

theorem shock_carrier (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ) :
    ∀ᵐ z ∂μ, z ∈ strip L T ∧ ShockAtom γ L U z.1 z.2 := by
  have : IsFiniteMeasure μ := hm.1
  have hs : ∀ᵐ z ∂μ, z ∈ strip L T := by
    rw [ae_iff]
    change μ (strip L T)ᶜ = 0
    have hs : MeasurableSet (strip L T) := measurableSet_Ioo.prod measurableSet_Ioo
    rw [measure_compl hs (measure_ne_top μ _),
      hm.strip,tsub_self]
  obtain ⟨h₁,h₂⟩ := pure_jump hg hL hT hr hk hb ha hm
  obtain ⟨A,hA,h₃⟩ := shock_borel hg hL hT hr hk hb ha
  have u : AtomicTests L T μ (fun t => jumpGain γ L (U t)) := by
    refine ⟨h₁.mono (fun _ ht x => (ht.1 x).1),?_,h₂⟩
    intro ψ hψ
    filter_upwards [h₁] with t ht
    obtain ⟨hd,hc,hp,_⟩ := test_slice hψ t
    exact ht.2 _ hd.continuous hc hp
  exact hs.and (u.carrier hs hA h₃ (h₁.mono fun _ ht x => (ht.1 x).2))

end Glass.JumpSign12
