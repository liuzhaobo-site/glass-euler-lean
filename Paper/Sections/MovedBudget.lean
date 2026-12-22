import Paper.Sections.MovedSlice
import Paper.Sections.SpatialVariation
import Paper.Sections.RateTotal

/-! §9.3. The cost of returning all allocations. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


theorem moved_budget (hg : 1 < γ) (hH : 0 ≤ H) {H₀ : ℝ → ℝ} (hp : IsCutProfile H₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N) →
      SharedSpeed F.a H₀ (meshWidth 0 N) → ∀ S : Finset κ,
      ∃ D : ℝ → ℝ, IntegrableOn D (Ioo 0 H) ∧
        (∫ t in Ioo 0 H, D t) ≤ K*√(meshWidth 0 N)*(bandsMass F.a F.d F.k 0)^2 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 H),
          Integrable (moved γ F H₀ S t) ∧ PrimitiveBound (moved γ F H₀ S t) (D t) := by
  obtain ⟨α,A,hα,hA,hu⟩ := spatial_variation hg hH hp
  obtain ⟨β,C,hβ,hC,hr⟩ := rate_total hg hH
  obtain ⟨η,B,hη,_,hs⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min (min α β) (min 1 (η/11)),16*A*C,by positivity,by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F y J O φ hv hsign hm hv' S
  obtain ⟨hab,h'⟩ := le_min_iff.mp hb.2
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hab
  obtain ⟨hb₁,hη'⟩ := le_min_iff.mp h'
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have ht := (hs (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,by linarith⟩ hv.motion hd hv.eq h₀).1
  obtain ⟨hi,hj,hk⟩ := hr b ⟨hb.1,hb'⟩ c hc hv
  refine ⟨_,(hj.mono_set Ioo_subset_Icc_self).const_mul (16*√(meshWidth 0 N)*A),?_,?_⟩
  · rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,← integral_Icc_eq_integral_Ioc]
    exact (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 16*√(meshWidth 0 N)*A)).trans_eq
      (by ring)
  filter_upwards [hi,ht.rate_support hm,ae_restrict_mem measurableSet_Icc] with t hti hts ht'
  exact moved_slice hg hm.small.1.le hti (hu b ⟨hb.1,ha⟩ c hc hv hsign S t ht') hts
    (hm.column_support (F := F) hp hv' S t ht')

end Glass
