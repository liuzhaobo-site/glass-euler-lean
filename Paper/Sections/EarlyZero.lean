import Paper.Sections.FixedBalances

/-! §8.5. The exact signed balance before any principal wave reaches the mesh. -/
open Set MeasureTheory Filter
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

theorem ExactMass.early_zero (he : ExactMass a d k P)
    (hd : d.Balances (spaceRate P ∘ ld)) (hk : k.Balances (spaceRate P ∘ lk))
    (O : Finset κ) (h₀ : ∀ i ∈ O, d.m i 0 = 0) (h₁ : ∀ r, k.m r 0 = 0)
    {T C : ℝ} (hT : T ∈ Icc 0 H)
    (hr : ∀ᵐ s ∂volume.restrict (Icc 0 T), (∑ i ∈ O, spaceRate P (ld i) s) +
      (∑ r, spaceRate P (lk r) s) ≤ C * ((∑ i ∈ O, d.m i s) + ∑ r, k.m r s)) :
    ∀ s ∈ Icc 0 T, (∀ i ∈ O, d.m i s = 0) ∧ ∀ r, k.m r s = 0 := by
  let F := fun t => (∑ i ∈ O, spaceRate P (ld i) t) + ∑ r, spaceRate P (lk r) t
  let M := fun s => ∫ t in (0:ℝ)..s, F t
  have hd' (s : ℝ) (hs : s ≤ H) (i : κ) (_hi : i ∈ O) :
      IntegrableOn (spaceRate P (ld i)) (Icc 0 s) :=
    (hd.1 i).mono_set (Icc_subset_Icc_right hs)
  have hk' (s : ℝ) (hs : s ≤ H) (r : ν) (_hr : r ∈ Finset.univ) :
      IntegrableOn (spaceRate P (lk r)) (Icc 0 s) :=
    (hk.1 r).mono_set (Icc_subset_Icc_right hs)
  have hM (s : ℝ) (hs : s ∈ Icc 0 H) :
      M s = (∑ i ∈ O, d.m i s) + ∑ r, k.m r s := by
    unfold M F
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
      integral_add (integrable_finsetSum _ (hd' s hs.2)) (integrable_finsetSum _ (hk' s hs.2)),
      integral_finsetSum _ (hd' s hs.2), integral_finsetSum _ (hk' s hs.2)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(he s hs).2.1 i, TrialBand.signedMass, h₀ i hi, zero_add,
        intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]
      rfl
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [(he s hs).2.2 r, TrialBand.signedMass, h₁ r, zero_add,
        intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]
      rfl
  intro s hs
  have hsH : s ∈ Icc 0 H := Icc_subset_Icc_right hT.2 hs
  have hi : IntervalIntegrable F volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((integrable_finsetSum _ (hd' s hsH.2)).fun_add (integrable_finsetSum _ (hk' s hsH.2)))
  have hb : ∀ᵐ t ∂volume.restrict (Icc 0 s), deriv M t ≤ C * max (M t) 0 := by
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hr] with t hdt ht hrt
    have ht' : t ∈ uIcc 0 s := by rwa [uIcc_of_le hs.1]
    have hdm : deriv M t = F t := (hdt ht' 0 left_mem_uIcc).deriv
    have htH : t ∈ Icc 0 H := Icc_subset_Icc_right hsH.2 ht
    rw [hdm, hM t htH, max_eq_left (add_nonneg
      (Finset.sum_nonneg fun i _ => d.pos i t htH) (Finset.sum_nonneg fun r _ => k.pos r t htH))]
    exact hrt
  have hz := balance_comparison hs.1 (hi.absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc) (intervalIntegrable_const (c := C)) hb
  have hz' : M s ≤ 0 := by simpa [M] using hz
  rw [hM s hsH] at hz'
  have hdo : 0 ≤ ∑ i ∈ O, d.m i s := Finset.sum_nonneg fun i _ => d.pos i s hsH
  have hko : 0 ≤ ∑ r, k.m r s := Finset.sum_nonneg fun r _ => k.pos r s hsH
  constructor
  · intro i hi
    apply le_antisymm _ (d.pos i s hsH)
    exact (Finset.single_le_sum (fun j _ => d.pos j s hsH) hi).trans (by linarith)
  · intro r
    apply le_antisymm _ (k.pos r s hsH)
    exact (Finset.single_le_sum (fun j _ => k.pos j s hsH) (Finset.mem_univ r)).trans
      (by linarith)

end Glass
