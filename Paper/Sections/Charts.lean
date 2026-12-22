import Paper.Sections.Fixed
import Paper.Sections.Compact

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff NNReal ENNReal
namespace Glass

variable {γ L T ρ η : ℝ} {U : Path} {p : State}

theorem physical_conserved (hg : 1 < γ) {w : State} (hw : PhysicalW w) :
    Physical γ (conserved γ w) :=
  ⟨hw.1,by rw [pressure_conserved hg hw.1]; exact hw.2⟩

theorem conserved_primitive (hg : 1 < γ) (hu : Physical γ p) :
    conserved γ (primitive γ p) = p := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change (γ - 1) / p 0 * (p 2 - p 1 ^ 2 / 2) * p 0 / (γ-1) + p 1 ^ 2 / 2 = p 2
    have ht := hu.1
    have hn : 0 < γ - 1 := by linarith
    field_simp
    ring

theorem primitive_admissible (hg : 1 < γ) (hu : Admissible γ L T U) :
    Admissible γ L T (fun t x => conserved γ (primitive γ (U t x))) := by
  obtain ⟨K,hc,hk,hv⟩ := hu.2.1
  have he : ∀ᵐ z ∂volume.restrict (strip L T),
      U z.1 z.2 = conserved γ (primitive γ (U z.1 z.2)) := by
    filter_upwards [strip_mem hu hc.measurableSet hv] with z hz
    exact (conserved_primitive hg (hk hz)).symm
  have hw (E Q : State → ℝ) (φ : Test) :
      weak L T (fun t x => conserved γ (primitive γ (U t x))) E Q φ = weak L T U E Q φ := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [← hz]
  refine ⟨hu.1.congr he,⟨K,hc,hk,?_⟩,?_,?_⟩
  · intro t ht
    filter_upwards [hv t ht] with x hx
    rwa [conserved_primitive hg (hk hx)]
  · intro i φ hφ
    rw [hw]
    exact hu.2.2.1 i φ hφ
  · intro E Q hp φ hφ hn
    rw [hw]
    exact hu.2.2.2 E Q hp φ hφ hn

theorem primitive_smooth (γ : ℝ) :
    ContDiffOn ℝ ∞ (primitive γ) {u | Physical γ u} := by
  apply (contDiffOn_piLp _).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).contDiff.contDiffOn
  · exact (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffOn
  · exact pressure_smooth γ

theorem conserved_smooth (γ : ℝ) : ContDiff ℝ ∞ (conserved γ) := by
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff
  · change ContDiff ℝ ∞ (fun w : State => w 2 * w 0 / (γ-1) + w 1 ^ 2 / 2)
    simp only [div_eq_mul_inv]
    fun_prop

theorem primitive_uniform (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) (he : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∃ C : ℝ≥0, LipschitzOnWith C (primitive γ) (closedBall p ρ) ∧ C * ρ ≤ η := by
  refine hK.induction_on (p := fun s => ∃ r : ℝ, 0 < r ∧ ∀ p ∈ s,
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∃ C : ℝ≥0,
      LipschitzOnWith C (primitive γ) (closedBall p ρ) ∧ C * ρ ≤ η)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨r,hr,h'⟩
    exact ⟨r,hr,fun p hp => h' p (h hp)⟩
  · rintro s t ⟨r,hr,h⟩ ⟨r',hr',h'⟩
    refine ⟨min r r',lt_min hr hr',?_⟩
    rintro p (hp|hp) ρ hρ hle
    · exact h p hp ρ hρ (le_min_iff.mp hle).1
    · exact h' p hp ρ hρ (le_min_iff.mp hle).2
  · intro p hp
    obtain ⟨b,hb,hs⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds (hk hp))
    obtain ⟨C,hC⟩ := ((primitive_smooth γ).mono hs).exists_lipschitzOnWith
      (by decide) (convex_closedBall p b) (isCompact_closedBall p b)
    refine ⟨ball p (b/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hb)),
      min (b/2) (η/(C+1)),by positivity,?_⟩
    intro q hq ρ hρ hl
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl
    refine ⟨C,hC.mono ?_,?_⟩
    · intro x hx
      apply mem_closedBall.mpr
      exact (dist_triangle x q p).trans (by linarith [mem_ball.mp hq,mem_closedBall.mp hx])
    · linarith [(le_div_iff₀ (by positivity : 0 < (C:ℝ)+1)).mp h₂]

end Glass
