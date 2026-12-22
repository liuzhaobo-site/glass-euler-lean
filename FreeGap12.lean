import Next.GuardedSplit
import Next.PriorAgree

/-! The differential calculation in Paper.Sections.WaveVelocity and
Next.GuardedSplit uses only the motion law and acoustic speed bound.
Remove the legacy TrialRun.Valid hypothesis and feed (8.5) directly
into the simultaneous first-contact argument. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
variable {H t w γ b c V : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H}
    {p : State} {i j : Fin L}

theorem differential_gap (hg : 1 < γ) (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R) (ht : t ∈ Icc 0 H)
    (hb : bandsMass F.a F.d F.k t ≤ 2*V) (hV : 2*V ≤ 1/2) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hs : SharedSpeed F.a H₀ (meshWidth 0 N))
    (hφ : IsLeafKernel φ) (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hd : AdjacentGaps F.a H₀ (meshWidth 0 N) t) (hij : j.val = i.val + 1)
    (hz : groupWeight H₀ (meshWidth 0 N) (fun k => F.a.X k 0) t i j = 0)
    (hvel : ∀ l, F.v t (la l) = waveReference γ F H₀ t l *
      exp (-speedCorrection γ (bandsQ F.a F.d F.k t) (F.R t)
        (precedingWaves F.a H₀ (meshWidth 0 N) t l)))
    (hv' : ∀ l, F.v t (la l) ≤ 3/2) :
    -(3/2)*(∫ x in F.a.X i t + (meshWidth 0 N)^5..F.a.X j t - (meshWidth 0 N)^5,
      bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) ≤
      F.v t (la j) - F.v t (la i) := by
  let w := meshWidth 0 N
  let z : κ ⊕ ν → Labels (Fin L) κ ν := Sum.elim ld lk
  let Q := bandsQ F.a F.d F.k t
  let A := waveLeft F.a H₀ w t
  let B := waveRight F.a H₀ w t
  let M := waveMass F.a H₀ w t
  let E := fun l => speedCorrection γ Q (F.R t) (precedingWaves F.a H₀ w t l)
  let q := fun l x => F.a.labelDensity t x l
  let m := fun l => F.m t (la l)
  let W := fun u => Q (z u)
  let R := fun u => F.R t (z u)
  have hab : A i ≤ B i := sub_nonneg.mp (wave_width hc hw ht hs i).1
  have hbd : B i ≤ A j := hd.edge_order hc hw.1 hs ht (by omega) (not_lt.mpr hz.le)
  obtain ⟨hm,hm'⟩ := hv.fields ht hb
  have hr (u : κ ⊕ ν) : SpeedLabel γ V (R u) := by
    rcases u with l|r
    · refine Or.inr ⟨-1,Or.inr rfl,_,hm' l,?_⟩
      rw [neg_neg]
      exact (hv.right t ht l).2
    exact Or.inl (hv.fixed t ht r).1
  have hspec (u) := bandsQ_spec F.a F.d F.k ht (z u)
  have hsp (x) : HasDerivAt (fun y => stateMatrix γ (F.U t y))
      (stateMatrix γ (F.U t x) * speedMix γ 1 q m W R x) x := by
    have h := hv.spatial t ht x
    have he : mixR (fun e => Q e x) (F.R t) = speedMix γ 1 q m W R x := by
      unfold speedMix mixR
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc]
      change (∑ l, q l x • F.R t (la l)) + _ = _
      simp only [fun l => (hv.left t ht l).2]
      rfl
    rw [← he]
    exact h
  have he (l) : F.v t (la l) = waveModulus γ 1 (F.U t (A l)) (M l) (E l) := by
    rw [hvel,waveModulus,one_mul]
    rfl
  have hs' (l) := (he l).symm.trans_le (hv' l)
  have hcut : E j - E i = ∫ x in A i..B i, labelRateSum γ W R x :=
    hd.correction_dk hc hw.1 hs ht hij hz hg hv
  have hu := velocity_gap (U := F.U t) (q := q) (m := m) (w := W) (R := R)
    hg (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) hab hbd hV hm hr
    (fun l => (F.a.label_spec ht l).1) (fun u => (hspec u).1)
    (fun l => (F.a.label_spec ht l).2.2) (fun l => (F.a.label_spec ht l).2.1)
    (fun u => (hspec u).2.1) hsp (wave_mass_le ht F.a H₀ w i).1
    (wave_mass_le ht F.a H₀ w j).1 (wave_mass_interval hc hw ht hs hφ hf i hbd)
    hcut (hs' i) (hs' j)
  have hw' (x : ℝ) : (∑ u, W u x) =
      bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x := by
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨hi,hj⟩ := hd.edges hc hw.1 hs ht hij hz
  rw [← hi,← hj,he j,he i]
  simpa only [one_mul,hw'] using hu

theorem differential_split (hg : 1 < γ) (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (vel : ∀ l, AcousticBand H (-1) (F.a.X l))
    (hb : bandsMass F.a F.d F.k H ≤ 2*V) (hV : 2*V ≤ 1/2) (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hφ : IsLeafKernel φ) (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hm : GuardedMotion γ F H₀)
    (hflow : ∀ᵐ t ∂dx H, CenterFlow F t) :
    SplitDifferential F.a F.d F.k H₀ (meshWidth 0 N) (3/2) := by
  let w := meshWidth 0 N
  have hall : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l, ∃ v : ℝ,
      |v + (-1)| < 1/2 ∧ HasDerivAt (F.a.X l) v t := ae_all_iff.mpr vel
  unfold dx at hflow
  rw [restrict_Ioo_eq_restrict_Icc] at hflow
  filter_upwards [hflow,hm,hall,ae_restrict_mem measurableSet_Icc] with t ht hm' ha ht'
  intro hd i j hij hz
  have hv' (l) : F.v t (la l) ≤ 3/2 := by
    obtain ⟨u,hu,he⟩ := ha l
    rw [(ht.1 l).unique he]
    linarith only [(abs_lt.mp hu).2]
  have hd' : AdjacentGaps F.a H₀ w t := by
    intro r s he hp
    have h : 2*w^5 ≤ F.a.X s t - F.a.X r t := hd r s he hp
    linarith only [h]
  have hvel (l) := hm' hd' l ⟨l,(group_equivalence hc hw.1 _ t).refl _⟩
  have hb' := (bandsMass_mono F.a F.d F.k ht'
    (right_mem_Icc.mpr (ht'.1.trans ht'.2)) ht'.2).trans hb
  have hgap := differential_gap hg hv ht' hb' hV hc hw hs hφ hf hd' hij hz hvel hv'
  let Q := fun x => bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x
  have hder : deriv (splitGap F.a w i j) t = F.v t (la j) - F.v t (la i) :=
    (((ht.1 j).sub (ht.1 i)).sub_const (2*w^5)).deriv
  change -(3/2) * (∫ z in (0:ℝ)..splitGap F.a w i j t, Q (F.a.X i t+w^5+z)) ≤
    deriv (splitGap F.a w i j) t
  rw [hder,intervalIntegral.integral_comp_add_left Q,add_zero,
    show F.a.X i t+w^5+splitGap F.a w i j t = F.a.X j t-w^5 by unfold splitGap; ring]
  exact hgap


theorem free_split (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀)
    (hv : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (vel : ∀ l, AcousticBand H (-1) (F.a.X l))
    (hb : bandsMass F.a F.d F.k H ≤ 4*b) (hV : b ≤ 1/48)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (hT : H * √(meshWidth 0 N) ≤ 1/2)
    (hφ : IsLeafKernel φ) (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hm : GuardedMotion γ F H₀)
    (hflow : ∀ᵐ t ∂dx H, CenterFlow F t) :
    WaveMotion γ F H₀ ∧
    (∀ t ∈ Icc 0 H, ∀ i j : Fin L, i ≤ j →
      (F.a.X j 0-F.a.X i 0)/2 ≤ F.a.X j t-F.a.X i t) ∧
    ∀ t ∈ Icc 0 H, ∀ i j, groupWeight H₀ (meshWidth 0 N) (fun k => F.a.X k 0) t i j = 0 →
      2*(meshWidth 0 N)^5 ≤ |F.a.X j t-F.a.X i t| := by
  have h₀ := right_mem_Icc.mpr hH
  have ha := F.a.nonneg_total h₀
  have hd := F.d.nonneg_total h₀
  have hk := F.k.nonneg_total h₀
  have hb' : bandsMass F.a F.d F.k H ≤ 2*(2*b) := by linarith only [hb]
  have hg' := differential_split hg hv vel hb' (by linarith only [hV]) hc hw hφ hf hs hm hflow
  unfold bandsMass at hb
  obtain ⟨horder,hsep⟩ := hs.split_first (F := F.d) (G := F.k) hc hw hH hT
    (by norm_num : (0:ℝ) ≤ 3/2) (by linarith only [hV] : 8*(3/2)*(2*b) ≤ 1/2)
    (by linarith only [ha,hk,hb]) (by linarith only [ha,hd,hb]) hg'
  refine ⟨hm.wave ?_,horder,hsep⟩
  intro t ht i j hij hz
  have hle : i ≤ j := by omega
  have h₁ := horder t ht i j hle
  have h₂ := hsep t ht i j hz
  have h₀' : F.a.X i 0 ≤ F.a.X j 0 := hs.1 hle
  rw [abs_of_nonneg (by linarith only [h₁,h₀'])] at h₂
  linarith only [h₂]

end Glass.Reverse12.Weighted.RateMap

