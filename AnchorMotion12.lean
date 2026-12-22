import Resolved12
import Next.MeanTangent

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
    





variable {ρ d C K D : ℝ} {A₀ : ℝ≥0} {u : X → ℝ → SliceState L κ ν}

/-- The anchored matrix is triangular on the whole slab. -/
theorem triangular_mean {f : ℝ → GasMatrix} {p : Glass.State} {A : ℝ → GasMatrix}
    (hH : 0 ≤ H) (hac : AbsolutelyContinuousOnInterval A 0 H) (hi : IntervalIntegrable f volume 0 H)
    (ht : ∀ t, ∃ r s u, f t = triLie r s u)
    (he : ∀ t ∈ Icc (0:ℝ) H, A t = stateMatrix γ p + ∫ s in (0:ℝ)..t, f s) :
    A 0 = stateMatrix γ p ∧ AbsolutelyContinuousOnInterval A 0 H ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t = f t) ∧
    ∀ t ∈ Icc (0:ℝ) H, toTri (A t) = A t := by
  have h₀ := he 0 (left_mem_Icc.mpr hH)
  rw [intervalIntegral.integral_same,add_zero] at h₀
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t = f t := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t hd ht
    rw [uIcc_of_le hH] at hd
    have h := (hd (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hH)).const_add (stateMatrix γ p)
    apply HasDerivAt.deriv
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact he s (Ioo_subset_Icc_self hs)
  refine ⟨h₀,hac,hd,toTri_ac hac (by rw [h₀,toTri_stateMatrix]) ?_⟩
  filter_upwards [hd] with t h
  rw [h]
  exact ht t

namespace Inputs
variable (g : Inputs γ ρ d H u A₀)
    (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (book : X → ℝ → ℝ → CrossingBook (Fin L) κ ν) (v : X)
    (hr : SpeedRange γ ρ d C K D) (hg : 1 < γ) (hc : IsCutProfile H₀)

theorem same_density (t : ℝ) :
    let F := g.run H₀ hφ hw Y S τ book 0 v
    sliceQ φ (meshWidth 0 N) Y (u v t) = bandsQ F.a F.d F.k t := by
  funext i
  rcases i with (l|i)|k <;> rfl

include g hr hg hc hφ hw in
theorem motion (hH : 0 ≤ H)
    (he : ∀ t ∈ Icc (0:ℝ) H, (u v t).2.2 = stateMatrix γ (reference γ) +
      ∫ s in (0:ℝ)..t, movingFlux γ H₀ φ (meshWidth 0 N) (initialCenters u) Y S τ u v s) :
    let F := g.run H₀ hφ hw Y S τ book 0 v
    BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R := by
  intro F
  let w := meshWidth 0 N
  let Z := initialCenters u v
  let f := movingFlux γ H₀ φ w (initialCenters u) Y S τ u v
  have hq := g.same_density H₀ hφ hw Y S τ book v
  dsimp only at hq
  have hf (t : ℝ) : f t = -(∫ x in (0:ℝ)..1, stateMatrix γ (F.U t x) *
      mixPhi (fun e => bandsQ F.a F.d F.k t e x) (F.v t) (F.R t)) := by
    simp only [f,movingFlux,sliceFlux,slicePhi,w,hq]
    <;> rfl
  have hi : IntervalIntegrable f volume 0 H := by
    obtain ⟨J,hJ,hb⟩ := hr.flux_size hg
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne (C := J*d)).mono'
      (g.toDomain.flux_measurable hr hg hc hφ hw (initialCenters u) Y S τ v).aestronglyMeasurable ?_
    exact ae_of_all _ fun t => (hb hc hφ hw Z Y S τ t (pattern H₀ w Z t) t (u v t)
      (g.small v t) (g.anchor v t)).trans (mul_le_mul_of_nonneg_left (g.small v t) hJ.le)
  have htri (t) : ∃ r s u, f t = triLie r s u := by
    rw [hf]
    refine mean_tangent γ (F.U t) (bandsQ F.a F.d F.k t) (F.v t) (F.R t) ?_
    rintro ((l|i)|k) <;> exact ⟨_,_,_,rfl⟩
  have hac : AbsolutelyContinuousOnInterval F.A 0 H := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := A₀)
    rw [uIcc_of_le hH]
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := (g.lip v).dist_le_mul s hs t ht
    rw [Prod.dist_eq,Prod.dist_eq (x := (u v s).2),max_le_iff,max_le_iff] at h
    exact h.2.2
  obtain ⟨h₀,ha,hd,ht⟩ := triangular_mean (A := F.A) hH hac hi htri he
  have hr' (t : ℝ) (ht' : t ∈ Icc (0:ℝ) H) :
      Reconstructed γ (fun x => mixR (fun e => bandsQ F.a F.d F.k t e x) (F.R t))
        (F.A t) (C*d) (F.U t) := by
    rw [← ht t ht']
    have hh := (hr.estimates hc hφ hw Z Y S t (u v t) d (g.small v t) le_rfl (g.anchor v t)).2.2.2
    unfold sliceR at hh
    simp only [hq] at hh
    exact hh
  refine ⟨fun t h => (hr' t h).physical,?_,fun t h l => ⟨?_,rfl⟩,
    fun t h i => ⟨?_,rfl⟩,fun _ _ _ => ⟨rfl,rfl⟩,fun t h => (hr' t h).slice.2,h₀,ha,?_,
    fun t h => (hr' t h).slice.1⟩
  · exact fun t _ e => (hr.velocity_bound hg hc hφ hw Z Y S τ t (pattern H₀ w Z t)
      t (u v t) (g.small v t) (g.anchor v t) e).trans (by norm_num)
  · have hs : (∑ i, F.a.m i t) ≤ F.a.total t :=
      Finset.sum_le_sum fun i _ => (F.a.running h i).2 _ (right_mem_Icc.mpr h.1)
    refine Icc_subset_Icc_right hs (blendMass_bounds
      (p := groupWeight H₀ w Z t) ?_ (fun i => F.a.pos i t h) l)
    intro i j
    unfold groupWeight cutArray
    split
    · exact right_mem_Icc.mpr zero_le_one
    exact cutWeight_range hc _ _ _
  · change (if i ∈ S then F.d.m i t else 0) ∈ Icc 0 (F.d.total t)
    split
    · exact ⟨F.d.pos i t h,((F.d.running h i).2 _ (right_mem_Icc.mpr h.1)).trans
        (Finset.single_le_sum (f := fun j => runningMass (F.d.m j) t)
          (fun j _ => (F.d.running h j).1) (Finset.mem_univ i))⟩
    exact left_mem_Icc.mpr (F.d.nonneg_total h)
  filter_upwards [hd] with t h
  exact h.trans (hf t)

end Inputs



end RateMap
end Glass.Reverse12.Weighted

