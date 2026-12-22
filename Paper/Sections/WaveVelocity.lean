import Paper.Sections.WaveAdjacentCorrection
import Paper.Sections.WaveDensity

/-! §8.3. Velocity comparison on a single time slice. A transverse
increment inside the left envelope cancels from the corrected velocities,
so only the open gap between the two facing edges contributes. -/
noncomputable section
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c V : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H}
    {p : State} {i j : Fin L}

theorem wave_mass_interval (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w)
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (w^5)) (i : Fin L)
    {d : ℝ} (hd : waveRight a H₀ w t i ≤ d) :
    waveMass a H₀ w t i ≤ ∑ l, ∫ x in waveLeft a H₀ w t i..d, a.labelDensity t x l := by
  let A := waveLeft a H₀ w t i
  let B := waveRight a H₀ w t i
  have hab : A ≤ B := sub_nonneg.mp (wave_width hc hw ht hs i).1
  have h := (wave_density hc hw ht hs hφ hf i).1
  unfold waveMass activeMass
  apply Finset.sum_le_sum
  intro l _
  have hn (x : ℝ) := a.density_pos ht x l
  split
  · rename_i hl
    have he : (∫ x in A..B, a.labelDensity t x l) = a.m l t := h ⟨l,hl⟩
    change a.m l t ≤ ∫ x in A..d, a.labelDensity t x l
    rw [← he,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le (hab.trans hd)]
    exact setIntegral_mono_set (a.label_spec ht l).2.2.integrableOn
      (ae_of_all _ hn) (Ioc_subset_Ioc_right hd).eventuallySubset
  exact intervalIntegral.integral_nonneg_of_forall (hab.trans hd) hn

theorem wave_velocity_gap (hg : 1 < γ) (hv : F.Valid γ p c b) (ht : t ∈ Icc 0 H)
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
  obtain ⟨hm,hm'⟩ := hv.motion.fields ht hb
  have hr (u : κ ⊕ ν) : SpeedLabel γ V (R u) := by
    rcases u with l|r
    · refine Or.inr ⟨-1,Or.inr rfl,_,hm' l,?_⟩
      rw [neg_neg]
      exact (hv.motion.right t ht l).2
    exact Or.inl (hv.motion.fixed t ht r).1
  have hspec (u) := bandsQ_spec F.a F.d F.k ht (z u)
  have hsp (x) : HasDerivAt (fun y => stateMatrix γ (F.U t y))
      (stateMatrix γ (F.U t x) * speedMix γ 1 q m W R x) x := by
    have h := hv.motion.spatial t ht x
    have he : mixR (fun e => Q e x) (F.R t) = speedMix γ 1 q m W R x := by
      unfold speedMix mixR
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc]
      change (∑ l, q l x • F.R t (la l)) + _ = _
      simp only [fun l => (hv.motion.left t ht l).2]
      rfl
    rw [← he]
    exact h
  have he (l) : F.v t (la l) = waveModulus γ 1 (F.U t (A l)) (M l) (E l) := by
    rw [hvel,waveModulus,one_mul]
    rfl
  have hs' (l) := (he l).symm.trans_le (hv' l)
  have hcut : E j - E i = ∫ x in A i..B i, labelRateSum γ W R x :=
    hd.correction_dk hc hw.1 hs ht hij hz hg hv.motion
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

end Glass
