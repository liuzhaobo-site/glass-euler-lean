import MassBox12
import Resolved12

noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology NNReal
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

namespace RateMap
open LeafTable Metric
variable {X : Type} [TopologicalSpace X] {H B : ℝ} {R : ℝ≥0}
    {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}

/-- Both acoustic polarities are stored as rightward paths. The second
coordinate is negated when reading the state. -/
abbrev BoxSpace (L : ℕ) (κ ν : Type) (H : ℝ) :=
  ((Fin L → C(Window H,ℝ)) × (κ → C(Window H,ℝ))) ×
    (Labels (Fin L) κ ν → C(Window H,ℝ))

def box (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (H B : ℝ) (R : ℝ≥0) :
    Set (BoxSpace L κ ν H) :=
  (Set.pi univ (fun _ => pathBand H) ×ˢ Set.pi univ (fun _ => pathBand H)) ×ˢ
    massBox _ H B R

theorem box_geometry (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (H : ℝ)
    (hB : 0 ≤ B) (R : ℝ≥0) :
    IsCompact (box L κ ν H B R) ∧ Convex ℝ (box L κ ν H B R) ∧
    (box L κ ν H B R).Nonempty := by
  obtain ⟨hc,hv,f,hf⟩ := pathBand_geometry H
  refine ⟨((isCompact_univ_pi fun _ => hc).prod (isCompact_univ_pi fun _ => hc)).prod
    (compact_mass _ H B R),((convex_pi fun _ _ => hv).prod
    (convex_pi fun _ _ => hv)).prod (convex_mass _ H B R),
    ⟨((fun _ => f,fun _ => f),0),⟨fun _ _ => hf,fun _ _ => hf⟩,zero_mass _ H hB R⟩⟩

def slab (hH : 0 ≤ H) (f : C(Window H,ℝ)) (s : ℝ) := f (projIcc 0 H hH s)

theorem slab_lip (hH : 0 ≤ H) {f : C(Window H,ℝ)} (hf : f ∈ pathBand H) :
    LipschitzOnWith 2 (slab hH f) (Icc 0 H) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [slab,slab,projIcc_of_mem hH hs,projIcc_of_mem hH ht]
  simpa only [NNReal.coe_ofNat,Subtype.dist_eq] using
    RightBand.lip hf ⟨s,hs⟩ ⟨t,ht⟩

theorem slab_speeds (hH : 0 < H) {f : C(Window H,ℝ)} (hf : f ∈ pathBand H) :
    InSpeedBand H .a (slab hH.le f) ∧
    InSpeedBand H .d (fun t => -slab hH.le f t) := by
  let p := slab hH.le f
  have hm : MonotoneOn (fun t => p t - 3/4 * t) (Icc (0:ℝ) H) ∧
      MonotoneOn (fun t => 5/4 * t - p t) (Icc (0:ℝ) H) := by
    constructor <;> intro s hs t ht hst
    all_goals
      have h := hf.2 ⟨s,hs⟩ ⟨t,ht⟩ hst
      simp only at h
      simp only [p,slab,projIcc_of_mem hH.le hs,projIcc_of_mem hH.le ht]
      linarith [h.1,h.2]
  have ha : AbsolutelyContinuousOnInterval p 0 H := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 2)
    rw [uIcc_of_le hH.le]
    exact slab_lip hH.le hf
  have hs : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      HasDerivAt p (deriv p t) t ∧ 3/4 ≤ deriv p t ∧ deriv p t ≤ 5/4 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hd
    have ht' := uniqueDiffOn_Icc hH t ht
    have hp := (hd (by rwa [uIcc_of_le hH.le])).hasDerivAt
    have h₁ := hm.1.derivWithin_nonneg (x := t)
    have h₂ := hm.2.derivWithin_nonneg (x := t)
    have h₃ : HasDerivAt (fun t : ℝ => 3/4*t) (3/4) t := by
      simpa using ((hasDerivAt_id' t).const_mul (3/4:ℝ))
    have h₄ : HasDerivAt (fun t : ℝ => 5/4*t) (5/4) t := by
      simpa using ((hasDerivAt_id' t).const_mul (5/4:ℝ))
    exact ⟨hp,sub_nonneg.mp (h₁.trans_eq ((hp.sub h₃).hasDerivWithinAt.derivWithin ht')),
      sub_nonneg.mp (h₂.trans_eq ((h₄.sub hp).hasDerivWithinAt.derivWithin ht'))⟩
  constructor
  · filter_upwards [hs] with t ht
    exact ⟨_,⟨by linarith [ht.2.1],by linarith [ht.2.2]⟩,ht.1⟩
  filter_upwards [hs] with t ht
  exact ⟨_,⟨by linarith [ht.2.2],by linarith [ht.2.1]⟩,ht.1.neg⟩


def readBox (hH : 0 ≤ H) (p : X → ↥(box L κ ν H B R)) (v : X) (t : ℝ) :
    SliceState L κ ν :=
  ((fun i => slab hH ((p v).val.1.1 i) t,fun j => -slab hH ((p v).val.1.2 j) t),
    (fun e => slab hH ((p v).val.2 e) t,0))

theorem read_cont (hH : 0 ≤ H) {p : X → ↥(box L κ ν H B R)} (hp : Continuous p) :
    Continuous (Function.uncurry (readBox hH p)) := by
  have hc : Continuous (fun z : X × ℝ => (p z.1).val) := hp.subtype_val.comp continuous_fst
  have ht : Continuous (fun z : X × ℝ => projIcc 0 H hH z.2) :=
    continuous_projIcc.comp continuous_snd
  have he {ι : Type} {u : X × ℝ → ι → C(Window H,ℝ)} (hu : Continuous u) :
      Continuous (fun z i => slab hH (u z i) z.2) :=
    continuous_pi fun i => continuous_eval.comp (((continuous_apply i).comp hu).prodMk ht)
  exact ((he hc.fst.fst).prodMk (he hc.fst.snd).neg).prodMk
    ((he hc.snd).prodMk continuous_const)

omit [TopologicalSpace X] in
theorem read_lip (hH : 0 ≤ H) (p : X → ↥(box L κ ν H B R)) (v : X) :
    LipschitzOnWith (max 2 R) (readBox hH p v) (Icc 0 H) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hp := (p v).property
  have hR : 0 ≤ ((max 2 R:ℝ≥0):ℝ) * dist s t := by positivity
  simp only [readBox,Prod.dist_eq,max_le_iff]
  refine ⟨⟨(dist_pi_le_iff hR).mpr fun i => ?_,(dist_pi_le_iff hR).mpr fun i => ?_⟩,
    (dist_pi_le_iff hR).mpr fun i => ?_,by simpa only [dist_self] using hR⟩
  · exact ((slab_lip hH (hp.1.1 i (mem_univ _))).weaken (le_max_left _ R)).dist_le_mul s hs t ht
  · rw [dist_neg_neg]
    exact ((slab_lip hH (hp.1.2 i (mem_univ _))).weaken (le_max_left _ R)).dist_le_mul s hs t ht
  · rw [slab,slab,projIcc_of_mem hH hs,projIcc_of_mem hH ht]
    exact ((hp.2.1 i).2.weaken (le_max_right 2 R)).dist_le_mul ⟨s,hs⟩ ⟨t,ht⟩

theorem read_coordinates (hH : 0 < H) {p : X → ↥(box L κ ν H B R)} (hp : Continuous p) :
    Coordinates B H (readBox hH.le p) (max 2 R) := by
  refine ⟨read_cont hH.le hp,?_,read_lip hH.le p,
    fun v i => (slab_speeds hH ((p v).property.1.1 i (mem_univ _))).1,
    fun v i => (slab_speeds hH ((p v).property.1.2 i (mem_univ _))).2,
    fun v _ ht => read_running hH.le (p v).property.2 ht⟩
  intro v t
  have hs := (p v).property.2
  change positiveTotal _ ≤ B
  unfold positiveTotal
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hs.2 (fun _ => projIcc 0 H hH.le t))
  exact fun e _ => max_eq_left ((hs.1 e).1 _).1



end RateMap
end Glass.Reverse12.Weighted

