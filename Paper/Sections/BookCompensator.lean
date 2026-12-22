import Paper.Sections.AllocationTrial
import Paper.Sections.Compensator
import Paper.Sections.BookCharges

/-! §8.5. A fixed point of the compensator update with the actual spatially
integrated gains and charges. The signed balance is retained up to the proof
of nonnegativity. -/
noncomputable section
open Set MeasureTheory Filter
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

def earned (P : ℝ → ℝ → CrossingBook ι κ ν) (l : ι) (t : ℝ) :=
  ∫ x, (P t x).gain l

def runningGain (P : ℝ → ℝ → CrossingBook ι κ ν) (l : ι) (t : ℝ) :=
  ∫ y in (0:ℝ)..t, earned P l y

def runningDebit (P : ℝ → ℝ → CrossingBook ι κ ν) (H : ℝ) (l : ι) (t : ℝ) :=
  ∫ y in (0:ℝ)..t, debit P H l y

theorem BookTrial.earned_nonneg (ht : BookTrial a d k P h B) (l : ι) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ earned P l t := by
  filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc] with t hr hm
  apply integral_nonneg_of_ae
  filter_upwards [hr] with x hx
  obtain ⟨_,_,_,_,hs⟩ := hx
  unfold CrossingBook.gain
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun r _ => ?_)
  · simpa using (hs.ad l i).signed (Or.inl rfl) (a.density_pos hm x l) (d.density_pos hm x i)
  · simpa using (hs.ak l r).signed (Or.inl rfl) (a.density_pos hm x l) (k.density_pos hm x r)

theorem BookTrial.runningGain_mono (ht : BookTrial a d k P h B) (l : ι) :
    MonotoneOn (runningGain P l) (Icc 0 H) := by
  intro s hs t ht' hst
  have hi : IntegrableOn (earned P l) (Icc 0 H) := (ht.gain l).integral_prod_left
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht'.2
  unfold runningGain
  rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le ht'.1,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set (hi.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub (ht.earned_nonneg l))
    (Eventually.of_forall fun _ h => Icc_subset_Icc_right hst h)

theorem BookTrial.signed_account (ht : BookTrial a d k P h B) (l : ι)
    {t : ℝ} (ht' : t ∈ Icc 0 H) :
    a.signedMass (spaceRate P ∘ la) l t = a.m l 0 + runningGain P l t - runningDebit P H l t := by
  have hs : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht'.2
  have hi : IntegrableOn (earned P l) (Icc 0 H) := (ht.gain l).integral_prod_left
  have hm := ht.debitBalance (ht'.1.trans ht'.2) l
  have hac := hm.ac.mono (show uIcc 0 t ⊆ uIcc 0 H by
    rwa [uIcc_of_le ht'.1,uIcc_of_le (ht'.1.trans ht'.2)])
  have he := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht'.1,← integral_Icc_eq_integral_Ioc] at he
  have heq : deriv (a.signedMass (spaceRate P ∘ la) l) =ᵐ[volume.restrict (Icc 0 t)]
      (fun y => earned P l y - debit P H l y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hm.law] with y hy
    rw [hy,Pi.zero_apply,add_zero]
    rfl
  rw [integral_congr_ae heq,integral_sub (hi.mono_set hs)
    ((ht.debit_integrable l).mono_set hs)] at he
  have h₀ : a.signedMass (spaceRate P ∘ la) l 0 = a.m l 0 := by simp [TrialBand.signedMass]
  rw [h₀] at he
  unfold runningGain runningDebit
  rw [intervalIntegral.integral_of_le ht'.1,intervalIntegral.integral_of_le ht'.1,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  linarith only [he]

theorem BookTrial.fixed (ht : BookTrial a d k P h B) (hs : TrialBand.BandBounds a d k V)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B) (l : ι)
    (hf : a.m l 0 = max (runningDebit P H l H - runningGain P l H) 0) :
    a.signedMass (spaceRate P ∘ la) l H = 0 ∧ ∀ s ∈ Icc 0 H,
      a.m l s = a.signedMass (spaceRate P ∘ la) l s ∧
      a.m l s ∈ Icc 0 (runningDebit P H l H - runningDebit P H l s) := by
  have hm := ht.debitBalance hH l
  have hc := hm.ac.continuousOn
  rw [uIcc_of_le hH] at hc
  obtain ⟨hr,he⟩ := leaf_time_rate d k (i := .a) (fun h => by cases h) (fun h => by cases h)
    hH (by positivity : 0 ≤ 2*B/h) (a.lip l) (a.speed l) (a.shape l) (a.compact l)
    (a.nonneg l) (a.prob l) hs.td hs.tk hc hm.meas
    (LeafShares.bound d k hh hB (a.nonneg l) hm.split)
  have h₀ : a.signedMass (spaceRate P ∘ la) l 0 = a.m l 0 := by simp [TrialBand.signedMass]
  have hfix := compensator_fixed (D := runningDebit P H l) hH hm.ac
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr hr.1) (by
      filter_upwards [hm.law,hm.positive,he] with t ht' hn he'
      rw [ht',Pi.zero_apply,add_zero,← he']
      exact sub_le_self _ hn.2)
    (ht.runningGain_mono l) (fun t h => by rw [h₀,ht.signed_account l h]) (h₀.trans hf)
  refine ⟨hfix.1,fun s hs' => ?_⟩
  have hx := (hm.mass s hs').trans (hfix.2 s hs').1
  exact ⟨hx,hx.symm ▸ (hfix.2 s hs').2⟩

end Glass
