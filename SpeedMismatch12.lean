import PureSpeed12
import Tilted12
import WeightSign12

/-! Replace the speed of a signed connecting wave by a pure shock
speed based at the profile that moves. The resulting error is linear
in the other components, uniformly on compact sets. -/
noncomputable section
open Set Real Metric
namespace Glass.MixedGrid12
open Interaction12

def anchor (γ : ℝ) (d : Bool) (p q : Triple) := if d then p else signedFan γ p q
def transversePart (q : Triple) (i : Fin 3) := q-waveSlot i (entry q i)

theorem pureSpeed_reg {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 2 (fun z : Triple × ℝ => pureSpeed γ i z.1 z.2) := by
  have hr : ContDiff ℝ 2 (fun z : Triple × ℝ => acousticC γ z.1.1 z.1.2.2) := by
    unfold acousticC cOut
    fun_prop
  have hs : ContDiff ℝ 2 (fun z : Triple × ℝ => z.2) := contDiff_snd
  fin_cases i <;> simp [pureSpeed]
  · exact (hr.mul ((chi_reg hg).comp hs.neg)).neg
  · exact contDiff_const
  · exact hr.mul ((chi_reg hg).comp hs)

theorem fanSpeed_slot {γ : ℝ} (hg : 1 < γ) (p : Triple) (i : Fin 3) (x : ℝ) :
    fanSpeed γ p (waveSlot i x) i = pureSpeed γ i p x := by
  rw [fanSpeed_eq]
  have hh := speed_jump_id hg p.1 p.2.2 x
  have he : entry (waveSlot i x) i = x := by fin_cases i <;> simp [entry,waveSlot]
  simp only [basePoint,he,signedFan_slot]
  fin_cases i <;> simp [pureSpeed,signedWave,jump_neg hg,hh]

def mismatch (γ : ℝ) (d : Bool) (i : Fin 3) (z : Triple × Triple) :=
  fanSpeed γ z.1 z.2 i -
    pureSpeed γ i (anchor γ d z.1 z.2) (orient d*entry z.2 i)

theorem mismatch_slot {γ : ℝ} (hg : 1 < γ) (d : Bool) (p : Triple) (i : Fin 3) (x : ℝ) :
    mismatch γ d i (p,waveSlot i x) = 0 := by
  have he : entry (waveSlot i x) i = x := by fin_cases i <;> simp [waveSlot,entry]
  unfold mismatch
  dsimp only
  rw [he,fanSpeed_slot hg]
  cases d <;> simp [anchor,orient,signedFan_slot,pureSpeed_reverse hg]

theorem mismatch_estimate {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K)
    (d : Bool) (i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ q : Triple, ‖q‖ ≤ 1 →
      |mismatch γ d i (p,q)| ≤ C*‖transversePart q i‖ := by
  let B := K ×ˢ closedBall (0 : Triple) 1
  have hB : IsCompact B := hK.prod (isCompact_closedBall _ _)
  have ha : ContDiff ℝ 2 (fun z : Triple × Triple => anchor γ d z.1 z.2) := by
    cases d
    · exact signedFan_reg hg
    exact contDiff_fst
  have h₁ : ContDiff ℝ 2 (mismatch γ d i) := (fanSpeed_reg hg i).sub
    ((pureSpeed_reg hg i).comp (ha.prodMk (contDiff_const.mul (entry_reg i))))
  have h₂ : ContDiff ℝ 1 (mismatch γ d i) := h₁.of_le (by decide)
  obtain ⟨C,hC⟩ := h₂.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
  refine ⟨(C:ℝ)+1,by positivity,?_⟩
  intro p hp q hq
  have ht : (p,q) ∈ B := ⟨hp,by simpa using hq⟩
  have hu : (p,waveSlot i (entry q i)) ∈ B :=
    ⟨hp,by simpa [waveSlot_norm] using (entry_le q i).trans hq⟩
  have hb := hC.norm_sub_le ht hu
  rw [mismatch_slot hg,sub_zero,Real.norm_eq_abs] at hb
  refine hb.trans ?_
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem signedSpeed_pure {γ : ℝ} (hg : 1 < γ) (i : Fin 3) (σ : ℝ) (p : Triple) :
    signedSpeed γ i σ p = pureSpeed γ i p σ := by
  have h := speed_jump_id hg p.1 p.2.2 σ
  fin_cases i <;> simp [pureSpeed,signedSpeed,signedWave,jump_neg hg,h]

theorem pureSpeed_zero (γ : ℝ) (i : Fin 3) (p : Triple) :
    pureSpeed γ i p 0 = Glass.fanSpeed γ i p := by
  fin_cases i <;> simp [pureSpeed,Glass.fanSpeed]

theorem physical_mismatch {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K)
    (i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ p σ s δ, FrontAccuracy γ δ K p i σ s →
      |s-pureSpeed γ i p σ| ≤ C*δ := by
  let B := K ×ˢ Icc (-1:ℝ) 1
  have hB : IsCompact B := hK.prod isCompact_Icc
  have hh : ContDiff ℝ 1 (fun z : Triple × ℝ => pureSpeed γ i z.1 z.2) :=
    (pureSpeed_reg hg i).of_le (by decide)
  obtain ⟨C,hC⟩ := hh.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
  obtain ⟨D,hD,hL⟩ := wave_magnitude hg hK
  refine ⟨1+(C:ℝ)*(D+1),by positivity,?_⟩
  intro p σ s δ ha
  obtain ⟨hp,hw,hσ,hs⟩ := ha
  split at hs
  next h =>
    have he : rowShockSpeed γ i σ p = pureSpeed γ i p σ := by
      rw [← signedSpeed_pure hg]
      rcases h with h|h
      · simp only [rowShockSpeed,signedSpeed,signedWave_compression h]
      simp [h,rowShockSpeed,signedSpeed]
    rw [he] at hs
    exact hs.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hs)
      (le_add_of_nonneg_right (by positivity)))
  next h =>
    have hσ₀ : 0 < σ := lt_of_not_ge (fun h' => h (Or.inl h'))
    let z := spaceWave γ i σ p
    have hδ := hσ₀.le.trans hs.1
    have hh (q : Triple) (hq : q ∈ K) (hd : ‖q-p‖ ≤ D*σ) :
        |Glass.fanSpeed γ i q-pureSpeed γ i p σ| ≤ (1+(C:ℝ)*(D+1))*δ := by
      have ht : (q,(0:ℝ)) ∈ B := ⟨hq,by norm_num⟩
      have hu : (p,σ) ∈ B := ⟨hp,abs_le.mp hσ⟩
      have hb := hC.norm_sub_le ht hu
      change ‖pureSpeed γ i q 0-pureSpeed γ i p σ‖ ≤ _ at hb
      rw [pureSpeed_zero,Real.norm_eq_abs] at hb
      refine hb.trans ?_
      have he : ‖(q,(0:ℝ))-(p,σ)‖ ≤ (D+1)*δ := by
        rw [Prod.norm_def]
        change max ‖q-p‖ ‖(0:ℝ)-σ‖ ≤ _
        rw [zero_sub,norm_neg,Real.norm_eq_abs,abs_of_pos hσ₀]
        exact max_le (hd.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
          hs.1 hσ₀.le (by positivity))) (hs.1.trans (le_mul_of_one_le_left hδ (by linarith)))
      linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (C:ℝ) by positivity),hδ]
    have hl := (hs.2.1 hσ₀)
    have ha := hh p hp (by rw [sub_self,norm_zero]; positivity)
    have hb := hh z hw (by simpa [abs_of_pos hσ₀] using hL i p hp σ hσ)
    have hr : s ≤ Glass.fanSpeed γ i z := hl.2
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,hl.1],
      by linarith only [(abs_le.mp hb).2,hr]⟩

end Glass.MixedGrid12

