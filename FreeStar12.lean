import FreeOrder12
import Sampling12

noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x B : ℝ} {L N n : ℕ} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}




namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}



open Rank


/-- The star component is read on every trial, before a fixed point is chosen. -/
def freeProfile (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ)
    (u : X → ℝ → SliceState L κ ν) (v : X) (t : ℝ) :=
  let σ := Tuple.sort (Z₀ v)
  sliceProfile γ H₀ φ w (starts Z₀ σ v) Y S t (branch u σ v t)

theorem scalar_samples {f : X → ℝ → ℝ} (h : Continuous f.uncurry) (n : ℕ) :
    Continuous (fun v => midSamples n (f v)) := by
  refine continuous_pi fun i => ?_
  have hi : ((i.val:ℝ)+1/4)/(n+1:ℕ) ≤ ((i.val:ℝ)+3/4)/(n+1:ℕ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold midSamples midMean midCell
  simp only [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hi]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h (((i.val:ℝ)+1/4)/(n+1:ℕ)) (((i.val:ℝ)+3/4)/(n+1:ℕ))).const_smul
    (2*((n+1:ℕ):ℝ))

theorem Domain.star (g : Domain γ ρ d u)
    (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ) (H : ℝ) (n : ℕ) :
    Continuous (fun v => midSamples n (entropy γ ∘ freeProfile γ H₀ φ w Z₀ Y S u v H)) := by
  let f := fun (σ : Chart L) v =>
    sliceProfile γ H₀ φ w (starts Z₀ σ v) Y S H (branch u σ v H)
  have h (σ : Chart L) : Continuous (fun v => midSamples n (entropy γ ∘ f σ v)) := by
    have d' := Rank.domain γ u g σ
    let q := fun z : X × ℝ => ((starts Z₀ σ z.1,H,branch u σ z.1 H),z.2)
    have hu : Continuous (fun z : X × ℝ => branch u σ z.1 H) :=
      d'.joint.comp' (f := fun z : X × ℝ => (z.1,H)) (by fun_prop)
    have hq : Continuous q := (((cont hz σ).comp continuous_fst).prodMk
      (continuous_const.prodMk hu)).prodMk continuous_snd
    have hf := (hr.continuousOn (L := L) hg hc hφ hw Y S le_rfl).comp_continuous
      (f := q) hq
        (fun z => ⟨⟨d'.small z.1 H,d'.anchor z.1 H⟩,mem_univ _⟩)
    apply scalar_samples (f := fun v => entropy γ ∘ f σ v)
    exact (entropy_smooth hg).continuousOn.comp_continuous hf
      (fun z => (hr.estimates hc hφ hw (starts Z₀ σ z.1) Y S H (branch u σ z.1 H) d
        (d'.small z.1 H) le_rfl (d'.anchor z.1 H)).2.2.2.physical z.2)
  apply continuous_iff_continuousAt.mpr
  intro v
  refine Rank.glue (v := v) (g := fun σ v => midSamples n (entropy γ ∘ f σ v)) hz
    (fun σ => (h σ).continuousAt) ?_
  intro σ π hs hp
  have he : f π v = f σ v := by
    unfold f starts branch
    rw [starts_between (Z₀ v) σ π,state_between _ σ π]
    exact swap_profile γ H₀ φ w (Z₀ v ∘ σ) Y S H _ _ (weights hs hp H₀ w H)
  rw [he]


end RateMap
end Glass.Reverse12.Weighted

