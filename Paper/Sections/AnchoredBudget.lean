import Paper.Sections.SourceBudget
import Paper.Sections.AnchorIntegral

/-! §9.3. The compatibility half of (9.5) from spatial increments. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩
variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}



theorem anchored_budget (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) ≃ ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → MeshSchedule J tag W F r i y O S φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalMotion γ F S → MeshRows γ F H₀ r tag i S →
      F.update J c b = z → F.Observables γ →
      (∀ t ∈ Icc 0 H, (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      LocalMix H (bandsQ F.a F.d F.k) F.R →
      let E := compatError (trialZ γ F.U) (trialPhi (bandsQ F.a F.d F.k) F.v F.R)
      (∀ᵐ t ∂dx H, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
        E t x - E t y = ∫ z in y..x, runSource γ F H₀ S t z) →
      IntegrableOn (Function.uncurry E) (strip 1 H) ∧
      (∫ z in strip 1 H, ‖E z.1 z.2‖) ≤ K * bandsMass F.a F.d F.k 0 * trialError c b n N := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨α,A,hα,hA,ha⟩ := anchor_integral hg hH'
  obtain ⟨β,hβ,hd⟩ := run_matrix_ac hg hH'
  obtain ⟨ε,c₁,C,hε,hc₁,hC,hr⟩ := source_budget hg hH hc hφ
  refine ⟨min (min α β) ε,min c₁ 1,A*C,by positivity,by positivity,by positivity,?_⟩
  intro b hb c hc' n
  obtain ⟨hab,he'⟩ := le_min_iff.mp hb.2
  obtain ⟨ha',hd'⟩ := le_min_iff.mp hab
  obtain ⟨hc₁',hc₂⟩ := le_min_iff.mp hc'.2
  filter_upwards [hr b ⟨hb.1,he'⟩ c ⟨hc'.1,hc₁'⟩ n] with N he
  intro κ ν _ _ L J tag F W z r i y O w S _ hv hm hseed hw hs ht hu hz ho hvel hm' E hinc
  have hsign := fun t h => And.intro
    (fun l => le_trans (by norm_num : (0:ℝ) ≤ 1/2) ((hvel t h).1 l).1) (hvel t h).2
  obtain ⟨D,hi,hD,hprim⟩ := he hv hm hseed hw hs ht hu hz ho hvel
  have hvar := hm'.variation
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.2)
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.1)
  obtain ⟨⟨J',hl⟩,_⟩ := hd b ⟨hb.1,hd'⟩ c ⟨hc'.1,hc₂⟩ hv hsign hvar
  have hme := hv.compat_aesm hg hH' hl
    (fun l => (ho.vel l).aestronglyMeasurable) (fun l => (ho.field l).aestronglyMeasurable)
  obtain ⟨hj,hbnd⟩ := ha b ⟨hb.1,ha'⟩ c ⟨hc'.1,hc₂⟩ hv hsign hl hi hme
    ((hprim.and hinc).mono fun _ h => ⟨_,h.1,h.2⟩)
  exact ⟨hj,hbnd.trans ((mul_le_mul_of_nonneg_left hD hA.le).trans_eq (by ring))⟩

end Glass
