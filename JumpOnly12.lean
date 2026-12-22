import ShockAtom12
import SpatialAtoms12
import Disintegrate12

/-! The production measure acts only through moving approximate jumps.
This is the Euler entropy jump representation in time-slice form. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ : ℝ} {p : State} {U : Path} {μ : Measure Plane}

theorem pure_jump (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U)
    (hm : VariationMeasure L T (entField γ U) (1,0) μ) :
    let M := fun t x => jumpGain γ L (U t) x
    (∀ᵐ t ∂dx T, (∀ x, 0 ≤ M t x ∧ (M t x ≠ 0 → ShockAtom γ L U t x)) ∧
      ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
        Summable (fun x => ψ x * M t x)) ∧
    ∀ φ : Test, IsTest L T φ →
      Integrable (fun t => ∑' x, φ (t,x) * M t x) (dx T) ∧
      (∫ z, φ z ∂μ) = ∫ t, ∑' x, φ (t,x) * M t x ∂dx T := by
  intro M
  have hl := conservation_timeLip hg hL hT hr hk hb ha.1 ha.2.2.1
  have h : ∀ᵐ t ∂dx T, ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 L → ∃ a, HasSum (fun x => ψ x * M t x) a ∧
        Tendsto (fun r => rate γ L U ψ r t) (𝓝[>] 0) (𝓝 a) := by
    filter_upwards [slice_sign_ae hg ha.1 hb hl (admissible_liu_ae hg ha hb),
      ae_restrict_mem measurableSet_Ioo] with t hs ht
    intro ψ hd hc hp
    exact spatial_atoms hg hL hr hk (hb.2 t (Ioo_subset_Icc_self ht)) hs hd hc hp
  constructor
  · filter_upwards [h,atom_support hg hL hT hr hk hb ha] with t ht h'
    exact ⟨h',fun ψ hd hc hp => (ht ψ hd hc hp).elim (fun _ h => h.1.summable)⟩
  intro φ hφ
  apply entropy_slices (M:=M) hg hL hT hr hk hb ha hm _ hφ
  filter_upwards [h] with t ht
  intro ψ hd hc hp
  obtain ⟨a,hs,ha⟩ := ht ψ hd hc hp
  rw [hs.tsum_eq]
  exact ha

end Glass.JumpSign12
