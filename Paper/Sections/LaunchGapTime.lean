import Paper.Sections.EdgeThreshold

/-! §8.3. Restart the edge estimate at a launch time. The translated
trial bands use no extension or zeroing of pre-launch masses. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Glass
variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j j₂ : SpeedBand}
    {s H V γ σ r : ℝ} {L N : ℝ≥0} {Y W : ℝ → ℝ}

private theorem launch_maps (hs : s ∈ Icc 0 H) :
    MapsTo (fun t => t+s) (Icc 0 (H-s)) (Icc 0 H) := by
  intro t ht
  exact ⟨add_nonneg ht.1 hs.1,add_le_of_le_sub_right ht.2⟩

private theorem launch_deriv {v t : ℝ} (h : HasDerivAt Y v (t+s)) :
    HasDerivAt (fun u => Y (u+s)) v t := by
  simpa only [Function.comp_def,mul_one] using h.comp t ((hasDerivAt_id' t).add_const s)

private theorem launch_lip (hs : s ∈ Icc 0 H) (hy : LipschitzOnWith L Y (Icc 0 H)) :
    LipschitzOnWith L (fun u => Y (u+s)) (Icc 0 (H-s)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  simpa only [dist_add_right] using
    hy.dist_le_mul (u+s) (launch_maps hs hu) (v+s) (launch_maps hs hv)

private theorem launch_speed (hs : s ∈ Icc 0 H) (hy : InSpeedBand H i Y) :
    InSpeedBand (H-s) i (fun u => Y (u+s)) := by
  filter_upwards [((measurePreserving_add_right volume s).quasiMeasurePreserving.restrict
    (launch_maps hs)).ae hy] with t ht
  obtain ⟨v,hv,hd⟩ := ht
  exact ⟨v,hv,launch_deriv hd⟩

def TrialBand.afterLaunch (F : TrialBand ι j H) (hs : s ∈ Icc 0 H) : TrialBand ι j (H-s) where
  X l t := F.X l (t+s)
  m l t := F.m l (t+s)
  φ := F.φ
  A := F.A
  lip l := launch_lip hs (F.lip l)
  speed l := launch_speed hs (F.speed l)
  cont l := (F.cont l).comp (continuous_id.add continuous_const).continuousOn (launch_maps hs)
  pos l t h := F.pos l (t+s) (launch_maps hs h)
  shape := F.shape
  compact := F.compact
  nonneg := F.nonneg
  prob := F.prob

theorem TrialBand.afterLaunch_total (F : TrialBand ι j H) (hs : s ∈ Icc 0 H) :
    (F.afterLaunch hs).total (H-s) ≤ F.total H := by
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨t,ht,he,_⟩ := runningMass_attains ((F.afterLaunch hs).cont l)
    (right_mem_Icc.mpr (sub_nonneg.mpr hs.2))
  rw [he]
  exact (F.running (right_mem_Icc.mpr (hs.1.trans hs.2)) l).2 (t+s) (launch_maps hs ht)

theorem edge_threshold_from (F : TrialBand ι j H) (G : TrialBand κ j₂ H)
    (hg : 1 < γ) (hσ : σ = 1 ∨ σ = -1)
    (hij : i ≠ j) (hik : i ≠ j₂) (hstart : s ∈ Icc 0 H) (hv : V ≤ 1/24)
    (hf : F.total H ≤ 2*V) (hg' : G.total H ≤ 2*V)
    (hy : LipschitzOnWith L Y (Icc 0 H)) (hw : LipschitzOnWith N W (Icc 0 H))
    (hs : InSpeedBand H i Y) (hr : 0 ≤ r) (h₀ : r < (W s-Y s)/2)
    (he : ∀ᵐ t ∂volume.restrict (Icc s H), r ≤ W t - Y t →
      ∃ v w : ℝ, HasDerivAt Y v t ∧ HasDerivAt W w t ∧ |v| ≤ 3/2 ∧ |w| ≤ 3/2 ∧
        EdgeEvolution γ σ V (Y t) (W t) v w (fun x =>
          bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)) :
    ∀ t ∈ Icc s H, (W s-Y s)/2 ≤ W t-Y t := by
  have hm : MapsTo (fun t => t+s) (Icc 0 (H-s)) (Icc s H) :=
    fun _ ht => ⟨le_add_of_nonneg_left ht.1,add_le_of_le_sub_right ht.2⟩
  have ha := ((measurePreserving_add_right volume s).quasiMeasurePreserving.restrict hm).ae he
  intro t ht
  have hu : t-s ∈ Icc 0 (H-s) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩
  have hh := edge_threshold (F.afterLaunch hstart) (G.afterLaunch hstart) hg hσ hij hik
    (sub_nonneg.mpr hstart.2) hv ((F.afterLaunch_total hstart).trans hf)
    ((G.afterLaunch_total hstart).trans hg') (launch_lip hstart hy) (launch_lip hstart hw)
    (launch_speed hstart hs) hr (by simpa only [zero_add] using h₀)
    (by
      filter_upwards [ha] with u hu'
      intro hgap
      obtain ⟨v,w,hv',hw',hv₁,hw₁,he'⟩ := hu' hgap
      exact ⟨v,w,launch_deriv hv',launch_deriv hw',hv₁,hw₁,he'⟩) (t-s) hu
  simpa only [zero_add,sub_add_cancel] using hh

end Glass
