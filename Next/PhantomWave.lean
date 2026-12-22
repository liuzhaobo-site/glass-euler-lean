import Next.SpaceWave
import Next.MixedWave
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Metric
namespace Glass

/-- Swapping a nonphysical coordinate increment past a physical wave
preserves the signed strength of the latter. The outgoing increment and
the exchange error have uniform bounds, also for zero incoming increment. -/
theorem phantom_wave {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ i : Fin 3, ∀ p ∈ K, ∀ x : ℝ, ∀ e : ℝ × ℝ × ℝ,
      |x| ≤ r → ‖e‖ ≤ r →
        ‖spaceWave γ i x (p+e) - (spaceWave γ i x p + e)‖ ≤ C * |x| * ‖e‖ ∧
        ∃ e' : ℝ × ℝ × ℝ, spaceWave γ i x (p+e) = spaceWave γ i x p + e' ∧
          ‖e'-e‖ ≤ C * |x| * ‖e‖ ∧ ‖e'‖ ≤ (1 + C * |x|) * ‖e‖ := by
  let F (z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (i : Fin 3) :=
    spaceWave γ i z.1.1 (z.2.1 + z.1.2 • z.2.2) -
      (spaceWave γ i z.1.1 z.2.1 + z.1.2 • z.2.2)
  have hf : ContDiff ℝ 2 F := by
    refine contDiff_pi.mpr fun i => ?_
    have ha : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) :=
      contDiff_fst
    have hb : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.2) :=
      contDiff_snd
    have he := ha.snd.smul hb.snd
    exact ((spaceWave_smooth hg i).comp (ha.fst.prodMk (hb.fst.add he))).sub
      (((spaceWave_smooth hg i).comp (ha.fst.prodMk hb.fst)).add he)
  obtain ⟨r,C,hr,hC,h⟩ := mixed_wave_compact (F := F)
    (hK.prod (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1)) (fun _ _ => hf.contDiffAt)
  refine ⟨r,C,hr,hC,?_⟩
  intro i p hp x e hx he
  let u := NormedSpace.normalize e
  have hu : u ∈ closedBall 0 1 := inv_norm_smul_mem_unitClosedBall e
  have h₀ (y : ℝ) : F ((0,y),p,u) = 0 := by
    funext j
    simp [F,spaceWave_zero hg]
  have h₁ : F ((x,0),p,u) = 0 := by
    funext j
    simp [F]
  have hb := h (p,u) ⟨hp,hu⟩ x ‖e‖ hx (by rwa [abs_of_nonneg (norm_nonneg e)])
  rw [h₁,h₀,h₀,sub_zero,sub_zero,add_zero,abs_of_nonneg (norm_nonneg e)] at hb
  have hd := (norm_le_pi_norm (F ((x,‖e‖),p,u)) i).trans hb
  simp only [F,u,NormedSpace.norm_smul_normalize] at hd
  let a := spaceWave γ i x p
  let d := spaceWave γ i x (p+e) - (a+e)
  have heq : spaceWave γ i x (p+e) = a + (e+d) := by
    unfold d
    abel
  refine ⟨hd,e+d,heq,?_,?_⟩
  · rw [add_sub_cancel_left]
    exact hd
  · rw [add_mul,one_mul]
    exact (norm_add_le e d).trans (add_le_add le_rfl hd)

end Glass
