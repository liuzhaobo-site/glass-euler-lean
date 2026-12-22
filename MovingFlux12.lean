import MotionParam12
import Next.PrefixMean

/-! Measurability and parameter stability of the signed spatial flux across both types of switch. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H}



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}




def movingFlux (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (u : X → ℝ → SliceState L κ ν) (v : X) (t : ℝ) :=
  sliceFlux γ H₀ φ w (Z₀ v) Y S τ t (pattern H₀ w (Z₀ v) t) t (u v t)

theorem flux_joint (h : SpeedRange γ ρ d C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (P : CutPattern L) :
    ContinuousOn (fun z : SliceState L κ ν × (Fin L → ℝ) × ℝ =>
      sliceFlux γ H₀ φ w z.2.1 Y S τ a P z.2.2 z.1)
      ({v : SliceState L κ ν | positiveTotal v.2.1 ≤ d ∧
        v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) ρ} ×ˢ univ) := by
  obtain ⟨A,hA,ha⟩ := h.flux_lip L κ ν hg hc hφ hw
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨A,hA⟩ ?_ ?_
  · exact fun v hv => (h.flux_continuous hg hc hφ hw Y S τ a P v hv.1 hv.2).continuousOn
  intro q _
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv v' hv'
  rw [dist_eq_norm]
  exact ha q.1 Y S τ a P q.2 v v' hv.1 hv'.1 hv.2 hv'.2

private theorem piecewise_observable {E I : Type} [MeasurableSpace E] [Countable I]
    (j : ℝ → I) (hj : ∀ i, MeasurableSet {t | j t = i}) (f : ℝ → E)
    (h : ∀ a, ∃ g : ℝ → E, Measurable g ∧ ∀ t, j t = j a → f t = g t) :
    Measurable f := by
  intro s hs
  have he : f ⁻¹' s = ⋃ i, {t | j t = i} ∩ (f ⁻¹' s) := by ext; simp
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i ∈ Set.range j
  · obtain ⟨a,rfl⟩ := hi
    obtain ⟨g,hg,heq⟩ := h a
    have hh : {t | j t = j a} ∩ (f ⁻¹' s) = {t | j t = j a} ∩ (g ⁻¹' s) := by
      ext t
      simp only [mem_inter_iff,mem_ofPred,mem_preimage]
      exact and_congr_right fun ht => by rw [heq t ht]
    rw [hh]
    exact (hj _).inter (hg hs)
  have hh : {t | j t = i} = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => hi ⟨t,ht⟩
  simp [hh]

namespace Domain
variable (g : Domain γ ρ d u) (hr : SpeedRange γ ρ d C K D)
  (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
include g hr hg hc hφ hw

theorem flux_measurable (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ)
    (τ : κ → ℝ) (v : X) :
    Measurable (movingFlux γ H₀ φ w Z₀ Y S τ u v) := by
  let j := fun t => (pattern H₀ w (Z₀ v) t, fun i => t < τ i)
  apply piecewise_observable j
  · rintro ⟨p,q⟩
    have he : {t | j t = (p,q)} =
        {t | pattern H₀ w (Z₀ v) t = p} ∩ ⋂ i, {t | (t < τ i ↔ q i)} := by
      ext t
      simp only [j,Prod.mk.injEq,mem_inter_iff,mem_ofPred,mem_iInter,funext_iff,eq_iff_iff]
    rw [he]
    apply (measurableSet_pattern hc w (Z₀ v) p).inter
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : q i
    · simpa only [h,iff_true] using (show MeasurableSet {t | t < τ i} from measurableSet_Iio)
    simpa only [h,iff_false,compl_ofPred] using
      (show MeasurableSet {t | t < τ i} from measurableSet_Iio).compl
  intro a
  let P := pattern H₀ w (Z₀ v) a
  have hu : Continuous (u v) := g.joint.comp' (f := fun t => (v,t)) (by fun_prop)
  have hl := (flux_joint hr hg hc hφ hw Y S τ a P).comp_continuous
    (hu.prodMk ((continuous_const (y := Z₀ v)).prodMk continuous_id))
    (fun t => ⟨⟨g.small v t,g.anchor v t⟩,mem_univ _⟩)
  refine ⟨_,hl.measurable,?_⟩
  intro t ht
  have hp : pattern H₀ w (Z₀ v) t = P := congrArg Prod.fst ht
  have ht' (i : κ) : t < τ i ↔ a < τ i := Iff.of_eq (congrFun (congrArg Prod.snd ht) i)
  have he : sliceVelocity γ H₀ φ w (Z₀ v) Y S τ t P t (u v t) =
      sliceVelocity γ H₀ φ w (Z₀ v) Y S τ a P t (u v t) := by
    funext e
    rcases e with (l|i)|k
    · rfl
    · simp only [sliceVelocity,Sum.elim_inl,Sum.elim_inr,rightVelocity,ht']
    · rfl
  simp only [movingFlux,Function.comp_apply,id_eq,hp,sliceFlux,slicePhi,he]

theorem flux_stable (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ)
    (τ : κ → ℝ) (v : X) :
    ∀ᵐ t, ContinuousAt (fun b => movingFlux γ H₀ φ w Z₀ Y S τ u b t) v := by
  filter_upwards [Measure.ae_ae_of_ae_prod (stable_profile_ae hc hw hz v)] with t ht
  obtain ⟨_,h⟩ := ht.exists
  let P := pattern H₀ w (Z₀ v) t
  have hu : Continuous (fun b => u b t) :=
    g.joint.comp' (f := fun b => (b,t)) (by fun_prop)
  have ht' := (flux_joint hr hg hc hφ hw Y S τ t P).comp_continuous
    (hu.prodMk (hz.prodMk (continuous_const (y := t))))
    (fun b => ⟨⟨g.small b t,g.anchor b t⟩,mem_univ _⟩)
  apply ht'.continuousAt.congr
  filter_upwards [h] with b hb
  have hp : pattern H₀ w (Z₀ b) t = P := funext fun i => funext fun j => propext (hb i j)
  unfold movingFlux
  rw [hp]
  rfl
end Domain



end RateMap
end Glass.Reverse12.Weighted

