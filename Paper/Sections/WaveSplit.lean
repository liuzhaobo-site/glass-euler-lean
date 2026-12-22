import Paper.Sections.WaveVelocity
import Paper.Sections.SplitFirst
import Paper.Sections.FieldEvolution
import Paper.Sections.WaveSumBudget

/-! §8.3. Apply the simultaneous gap estimate to the corrected a motions.
No separation between distinct a groups is required as an input. -/
open Set MeasureTheory Real Filter
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ b c V : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H}
    {p : State}

theorem wave_split_differential (hg : 1 < γ) (hv : F.Valid γ p c b)
    (hb : bandsMass F.a F.d F.k H ≤ 2*V) (hV : 2*V ≤ 1/2) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hφ : IsLeafKernel φ) (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hm : WaveMotion γ F H₀)
    (hflow : ∀ᵐ t ∂dx H, CenterFlow F t) :
    SplitDifferential F.a F.d F.k H₀ (meshWidth 0 N) (3/2) := by
  let w := meshWidth 0 N
  have hall : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l, ∃ v : ℝ,
      |v + (-1)| < 1/2 ∧ HasDerivAt (F.a.X l) v t := ae_all_iff.mpr hv.vel
  unfold dx at hflow
  rw [restrict_Ioo_eq_restrict_Icc] at hflow
  filter_upwards [hflow,hm,hall,ae_restrict_mem measurableSet_Icc] with t ht hm' ha ht'
  intro hd i j hij hz
  have hv' (l) : F.v t (la l) ≤ 3/2 := by
    obtain ⟨u,hu,he⟩ := ha l
    rw [(ht.1 l).unique he]
    linarith only [(abs_lt.mp hu).2]
  have hvel (l) := hm' l ⟨l,(group_equivalence hc hw.1 _ t).refl _⟩
  have hd' : AdjacentGaps F.a H₀ w t := by
    intro r s he hp
    have h : 2*w^5 ≤ F.a.X s t - F.a.X r t := hd r s he hp
    linarith only [h]
  have hb' := (bandsMass_mono F.a F.d F.k ht'
    (right_mem_Icc.mpr (ht'.1.trans ht'.2)) ht'.2).trans hb
  have hgap := wave_velocity_gap hg hv ht' hb' hV hc hw hs hφ hf hd' hij hz hvel hv'
  let Q := fun x => bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x
  have hder : deriv (splitGap F.a w i j) t = F.v t (la j) - F.v t (la i) :=
    (((ht.1 j).sub (ht.1 i)).sub_const (2*w^5)).deriv
  change -(3/2) * (∫ z in (0:ℝ)..splitGap F.a w i j t, Q (F.a.X i t+w^5+z)) ≤
    deriv (splitGap F.a w i j) t
  rw [hder,intervalIntegral.integral_comp_add_left Q,add_zero,
    show F.a.X i t+w^5+splitGap F.a w i j t = F.a.X j t-w^5 by unfold splitGap; ring]
  exact hgap

theorem wave_split (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ᶠ N : ℕ in atTop, ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b → IsLeafKernel φ →
      (∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5)) →
      SharedSpeed F.a H₀ (meshWidth 0 N) → WaveMotion γ F H₀ →
      (∀ᵐ t ∂dx H, CenterFlow F t) →
      (∀ t ∈ Icc 0 H, ∀ i j : Fin L, i ≤ j →
        (F.a.X j 0-F.a.X i 0)/2 ≤ F.a.X j t-F.a.X i t) ∧
      ∀ t ∈ Icc 0 H, ∀ i j, groupWeight H₀ (meshWidth 0 N) (fun k => F.a.X k 0) t i j = 0 →
        2*(meshWidth 0 N)^5 ≤ |F.a.X j t-F.a.X i t| := by
  obtain ⟨η,_,hη,_,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min (η/11) (1/264),by positivity,?_⟩
  intro b hb c hc'
  obtain ⟨he,hb'⟩ := le_min_iff.mp hb.2
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hlim : Tendsto (fun N : ℕ => H*√(meshWidth 0 N)) atTop (𝓝 0) := by
    simpa using hw.sqrt.const_mul H
  filter_upwards [wave_sum_width,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with N hwn hT
  intro κ ν _ _ L n F φ hv hφ hf hs hm hflow
  have h₀ := (hv.init.bounds ⟨hb.1.le,by linarith only [hb']⟩ hc'.2).2
  norm_num at h₀
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  obtain ⟨_,hstrength,hall,_⟩ := hu (11*b)
    ⟨mul_nonneg (by norm_num) hb.1.le,by linarith only [he]⟩ hv.motion hd hv.eq h₀
  have hder := wave_split_differential hg hv hall (by linarith only [hb']) hc hwn hφ hf hs hm hflow
  exact hs.split_first hc hwn hH (le_of_lt hT) (by norm_num : (0:ℝ) ≤ 3/2)
    (by linarith only [hb'] : 8*(3/2)*(11*b) ≤ 1/2) hstrength.bands.td hstrength.bands.tk hder

end Glass
