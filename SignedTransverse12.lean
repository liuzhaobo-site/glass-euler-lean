import SignedWave12
import Next.ContinuingStep
import Next.MixedWave
open Set Real Metric
noncomputable section
namespace Glass.Interaction12

private theorem slot_sub (i : Fin 3) (a b : ℝ) : waveSlot i a-waveSlot i b = waveSlot i (a-b) := by
  fin_cases i <;> simp [waveSlot] <;> rfl

/-- The transverse part of the base-change defect is a mixed product. -/
theorem signed_base_transverse {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ σ : ℝ, ∀ q : ℝ × ℝ × ℝ,
      |σ| ≤ r → ‖q‖ ≤ r →
      ‖(signedFan γ (signedWave γ i σ p) (q-waveSlot i σ)-signedFan γ p q)-
        (signedWave γ i (waveComponent i q-σ) (signedWave γ i σ p)-signedWave γ i (waveComponent i q) p)‖ ≤
        C*|σ| * ‖q-waveSlot i (waveComponent i q)‖ := by
  let E := ℝ × ℝ × ℝ
  let B : Set (E × ℝ × E) := K ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall 0 1)
  have hB : IsCompact B := hK.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  let F (z : (ℝ × ℝ) × (E × ℝ × E)) :=
    signedFan γ (signedWave γ i z.1.1 z.2.1)
      (waveSlot i z.2.2.1+z.1.2 • z.2.2.2-waveSlot i z.1.1)-
      signedFan γ z.2.1 (waveSlot i z.2.2.1+z.1.2 • z.2.2.2)
  have hslot : ContDiff ℝ 2 (waveSlot i) := by
    fin_cases i
    · change ContDiff ℝ 2 (fun x : ℝ => (x,(0:ℝ),(0:ℝ))); fun_prop
    · change ContDiff ℝ 2 (fun x : ℝ => ((0:ℝ),x,(0:ℝ))); fun_prop
    · change ContDiff ℝ 2 (fun x : ℝ => ((0:ℝ),(0:ℝ),x)); fun_prop
  have hs0 : waveSlot i 0 = 0 := by fin_cases i <;> rfl
  have hW : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (E × ℝ × E) => signedWave γ i z.1.1 z.2.1) :=
    (signedWave_reg hg i).comp (show ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (E × ℝ × E) => (z.1.1,z.2.1)) by fun_prop)
  have hq : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (E × ℝ × E) => waveSlot i z.2.2.1+z.1.2 • z.2.2.2) :=
    (hslot.comp (by fun_prop)).add (by fun_prop)
  have hp : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (E × ℝ × E) => z.2.1) := by fun_prop
  have hs : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (E × ℝ × E) => waveSlot i z.1.1) := hslot.comp (by fun_prop)
  have hF : ContDiff ℝ 2 F := ((signedFan_reg hg).comp (hW.prodMk (hq.sub hs))).sub
    ((signedFan_reg hg).comp (hp.prodMk hq))
  obtain ⟨d,D,hd,hD,bound⟩ := mixed_wave_compact (K := B) hB (fun _ _ => hF.contDiffAt)
  refine ⟨min (d/2) 1,D,by positivity,hD,?_⟩
  intro p hp σ q hσ hq0
  simp only [le_min_iff] at hσ hq0
  let t := waveComponent i q
  let u := q-waveSlot i t
  have ht : |t| ≤ ‖q‖ := by
    have h := waveComponent_error i q 0
    simpa [t,waveComponent] using h
  have hu : ‖u‖ ≤ 2*‖q‖ := by
    have h := norm_sub_le q (waveSlot i t)
    rw [waveSlot_norm] at h
    exact h.trans (by linarith)
  have hut : ‖u‖ ≤ d := hu.trans (by linarith [hq0.1])
  have htt : t ∈ Icc (-1:ℝ) 1 := abs_le.mp (ht.trans hq0.2)
  have hσ' : |σ| ≤ d := hσ.1.trans (by linarith)
  let v : E := ‖u‖⁻¹ • u
  have hdq : ‖u‖ • v = u := by
    by_cases hz : u = 0
    · simp [v,hz]
    · dsimp [v]; rw [smul_smul,mul_inv_cancel₀ (norm_pos_iff.mpr hz).ne',one_smul]
  have hv : v ∈ closedBall (0:E) 1 := by
    by_cases hz : u = 0
    · simp [v,hz]
    · rw [mem_closedBall_zero_iff]
      dsimp [v]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne']
  have hh := bound (p,t,v) ⟨hp,htt,hv⟩ σ ‖u‖ hσ' (by rwa [abs_of_nonneg (norm_nonneg u)])
  have hz (a : ℝ) : F ((0,a),(p,t,v)) = 0 := by simp [F,signedWave_zero,hs0]
  simp only [hz,sub_zero,add_zero,abs_of_nonneg (norm_nonneg u)] at hh
  dsimp [F] at hh
  rw [hdq,show waveSlot i t+u = q by unfold u; abel] at hh
  simp only [zero_smul,add_zero,slot_sub,signedFan_slot] at hh
  exact hh
end Glass.Interaction12
