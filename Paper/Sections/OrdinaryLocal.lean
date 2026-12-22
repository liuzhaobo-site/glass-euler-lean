import Paper.Sections.EdgeThreshold
import Paper.Sections.LocalLaunchMass

/-! §8.3. Ordinary d centres are compared in elapsed time from their
common launch. At observation time T the horizon for batch k is T−τₖ.
Positive mass always refers to observation, since all launches start
at zero. Intersections of supports include contacts at endpoints. -/
noncomputable section
open Real Set MeasureTheory
open scoped Classical NNReal
namespace Glass

variable {γ V w B K H b : ℝ} {P : ℕ} {H₀ φ X m : ℝ → ℝ}
    {α β ι κ : Type}

/-- The list of supplying cells is specific to the label. All their
candidate indices refer to this same physical centre at launch. -/
def OrdinaryBirth (H₀ : ℝ → ℝ) (w K H b : ℝ) (Y : Fin P → ℝ) (X m : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (z : Fin n → ℝ) (j : Fin n → Fin (launchSize w)) (a : Fin n → ℝ)
      (R f : ℝ → ℝ),
    (∀ i, launchGrid w (z i) (j i) = X 0) ∧
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ b ∧
    AbsolutelyContinuousOnInterval m 0 H ∧ m 0 = 0 ∧
    IntervalIntegrable R volume 0 H ∧ IntervalIntegrable f volume 0 H ∧
    (∀ᵐ u ∂volume.restrict (Icc 0 H), 0 ≤ f u) ∧
    (∀ᵐ u ∂volume.restrict (Icc 0 H), deriv m u = R u*m u + f u) ∧
    (∫ u in (0:ℝ)..H, |R u|) ≤ K ∧
    (∫ u in (0:ℝ)..H, f u) =
      ∑ i, launchWeight H₀ w (launchGrid w (z i)) Y (j i) * a i

theorem OrdinaryBirth.bounds {Y : Fin P → ℝ} (h : OrdinaryBirth H₀ w K H b Y X m)
    (hc : IsCutProfile H₀) (hw : 0 < w) (hr : w ≤ launchResolution P) (ht : 0 ≤ H) :
    m H ∈ Icc 0 ((4*exp K)*√w*b) ∧ (0 < m H → ∀ i, w < |X 0 - Y i|) := by
  obtain ⟨n,z,j,a,R,f,hz,ha,hs,hm,h₀,hi,hf,hn,he,hk,heq⟩ := h
  have hb := birth_factor ht hm h₀.ge hi hf hn he hk
  refine ⟨⟨?_,launch_single_mass hc hw hr z Y j a ha hs ht hm h₀ hi hf hn he hk heq⟩,?_⟩
  · refine le_trans ?_ hb.1
    rw [h₀,zero_add]
    exact mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg_of_ae_restrict ht hn)
  intro hp i
  by_contra! hnear
  have hzero (l : Fin n) : launchWeight H₀ w (launchGrid w (z l)) Y (j l) = 0 := by
    obtain ⟨_,hv,hu⟩ := launchGrid_weights hc hw hr (z l) Y
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hv (j l)).1
    exact hnear.not_gt (by rw [← hz l]; exact hu (j l) hpos i)
  have he' := hb.2
  simp only [h₀,heq,hzero,zero_mul,Finset.sum_const_zero,zero_add,mul_zero] at he'
  exact hp.not_ge he'

variable [Fintype α] [Fintype β]

/-- Motion of a single launch against the transverse a and k families.
Only the initial separation is assumed. For two ordinary labels both
edges are their centres, including for a nonzero mass. -/
structure OrdinaryMotion (γ V w H : ℝ) (F : TrialBand α .a H) (G : TrialBand β .k H)
    (Y m : ι → ℝ → ℝ) : Prop where
  acoustic : F.total H ≤ 2*V
  stationary : G.total H ≤ 2*V
  lip : ∀ i, ∃ L : ℝ≥0, LipschitzOnWith L (Y i) (Icc 0 H)
  speed : ∀ i, InSpeedBand H .d (Y i)
  initial : ∀ i j, 0 < m i H → 0 < m j H → i ≠ j → w ≤ |Y i 0 - Y j 0|
  motion : ∀ i j, 0 < m i H → 0 < m j H → Y i 0 < Y j 0 →
    ∀ᵐ t ∂volume.restrict (Icc 0 H), 2*w^5 ≤ Y j t - Y i t →
      ∃ v u : ℝ, HasDerivAt (Y i) v t ∧ HasDerivAt (Y j) u t ∧ |v| ≤ 3/2 ∧ |u| ≤ 3/2 ∧
        EdgeEvolution γ (-1) V (Y i t) (Y j t) v u (fun x =>
          bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)

theorem OrdinaryMotion.separated {F : TrialBand α .a H} {G : TrialBand β .k H}
    {Y m : ι → ℝ → ℝ} (h : OrdinaryMotion γ V w H F G Y m)
    (hg : 1 < γ) (hv : V ≤ 1/24) (hw : 0 < w) (hs : w ≤ 1/4) (ht : 0 ≤ H)
    (i j : ι) (hi : 0 < m i H) (hj : 0 < m j H) (hne : i ≠ j) :
    ∀ t ∈ Icc 0 H, w/2 ≤ |Y i t - Y j t| := by
  have hsmall : w^5 ≤ w*(1/4)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hs 4) hw.le
  have order (l k : ι) (hl : 0 < m l H) (hk : 0 < m k H) (hgap : w ≤ Y k 0-Y l 0)
      (t : ℝ) (ht' : t ∈ Icc 0 H) : w/2 ≤ Y k t-Y l t := by
    obtain ⟨L,hL⟩ := h.lip l
    obtain ⟨N,hN⟩ := h.lip k
    have h₀ : 2*w^5 < (Y k 0-Y l 0)/2 := by linarith only [hw,hgap,hsmall]
    have hp := edge_threshold F G hg (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
      (i := .d) (by intro e; cases e) (by intro e; cases e) ht hv h.acoustic h.stationary hL hN
      (h.speed l) (by positivity) h₀ (h.motion l k hl hk (sub_pos.mp (hw.trans_le hgap))) t ht'
    exact (div_le_div_of_nonneg_right hgap (by norm_num : (0:ℝ) ≤ 2)).trans hp
  have hgap := h.initial i j hi hj hne
  intro t ht'
  rcases le_total (Y i 0) (Y j 0) with hle | hle
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
    rw [abs_sub_comm]
    exact (order i j hi hj hgap t ht').trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
    exact (order j i hj hi hgap t ht').trans (le_abs_self _)

variable [Fintype ι] [Fintype κ]

/-- An integral over a window is at most the sum of full masses of
the shapes which meet that window. -/
theorem ordinary_integral_le (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y m : κ → ι → ℝ) (hm : ∀ k i, 0 ≤ m k i) (S : Set ℝ) :
    (∫ x in S, ∑ k, ∑ i, m k i * leafShape φ (w^5) (x-Y k i)) ≤
      ∑ k, ∑ i ∈ Finset.univ.filter (fun i =>
        (tsupport (fun x => leafShape φ (w^5) (x-Y k i)) ∩ S).Nonempty), m k i := by
  have hi (k i) := leaf_density_integral (y := Y k i) hφ (pow_pos hw 5) (hm k i)
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun i _ =>
    (hi k i).1.integrableOn)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ (fun i _ => (hi k i).1.integrableOn), Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact (setIntegral_le_integral (hi k i).1 (ae_of_all _ (hi k i).2.1)).trans_eq
      (hi k i).2.2
  · rename_i hn
    apply le_of_eq
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hz : x ∉ tsupport (fun y => leafShape φ (w^5) (y-Y k i)) :=
      fun h => hn ⟨x,h,hx⟩
    have he := image_eq_zero_of_notMem_tsupport hz
    exact mul_eq_zero_of_right _ he

/-- At a common observation time, each launch has its own elapsed
duration H k. The total birth budget is counted once per launch. -/
theorem ordinary_local (hg : 1 < γ) (hv : V ≤ 1/24) (hφ : IsLeafKernel φ)
    (hc : IsCutProfile H₀) (hw : 0 < w) (hr : w ≤ launchResolution P)
    (H birth : κ → ℝ) (principal : κ → Fin P → ℝ) (Y m : κ → ι → ℝ → ℝ)
    (F : ∀ k, TrialBand α .a (H k)) (G : ∀ k, TrialBand β .k (H k))
    (ht : ∀ k, 0 ≤ H k) (hb : ∀ k, 0 ≤ birth k) (htot : ∑ k, birth k ≤ B*V^2)
    (hm : ∀ k i, OrdinaryBirth H₀ w K (H k) (birth k) (principal k) (Y k i) (m k i))
    (he : ∀ k, OrdinaryMotion γ V w (H k) (F k) (G k) (Y k) (m k)) (l : ℝ) :
    let X := fun k i => Y k i (H k)
    let M := fun k i => m k i (H k)
    let S := Icc l (l+4*w^5)
    let D := ∑ k, ∑ i ∈ Finset.univ.filter (fun i =>
      (tsupport (fun x => leafShape φ (w^5) (x-X k i)) ∩ S).Nonempty), M k i
    (∫ x in S, ∑ k, ∑ i, M k i * leafShape φ (w^5) (x-X k i)) ≤ D ∧
      D ≤ (4*exp K)*B*√w*V^2 := by
  intro X M S D
  have hs : w ≤ 1/4 := by
    have h := (launchGrid_small hw hr).1
    nlinarith only [Real.sq_sqrt hw.le, pow_le_pow_left₀ (sqrt_nonneg w) h 2]
  have hmass (k i) : M k i ∈ Icc 0 ((4*exp K)*√w*birth k) :=
    ((hm k i).bounds hc hw hr (ht k)).1
  have hn : ∀ k i, 0 ≤ M k i := fun k i => (hmass k i).1
  refine ⟨ordinary_integral_le hφ hw X M hn S,
    local_leaf_mass hφ hw hs X M birth ?_ hn hb (by positivity)
      (fun k i => (hmass k i).2) htot l⟩
  intro k i j hi hj hij
  have hsep : w/2 ≤ |X k i-X k j| :=
    (he k).separated hg hv hw hs (ht k) i j hi hj hij (H k) (right_mem_Icc.mpr (ht k))
  linarith only [hsep,pow_pos hw 5]

end Glass

