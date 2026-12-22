import Paper.Sections.RateLipschitz
import Paper.Sections.BandIncrements
import Paper.Sections.MeshPlan
import Paper.Sections.TrialRun
import Paper.Sections.Stop

/-! The smooth-label hypothesis for the actual finite mesh follows from
the trial equations and kernel choices, prior to fixing the signed masses. -/
open Set
open scoped NNReal
namespace Glass
variable {ι κ ν : Type} {H h B w : ℝ} {φ : ℝ → ℝ}

theorem TrialBand.smooth_of_shape {i : SpeedBand} (F : TrialBand ι i H)
    {C : ℝ≥0} (hm : ∀ l, LipschitzOnWith C (F.m l) (Icc 0 H))
    (hp : IsLeafKernel φ) (hf : ∀ l, F.φ l = leafShape φ w) :
    F.SmoothLabels := by
  refine ⟨fun l => ⟨C,hm l⟩,?_⟩
  intro l
  have he := F.compact l
  rw [hf l] at he ⊢
  exact ContDiff.lipschitzWith_of_hasCompactSupport he (leafShape_smooth hp w) (by simp)

variable [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}
    {y : ν → ℝ} {J : Finset ι} {O : Finset κ}

theorem BookTrial.smooth_labels (ht : BookTrial a d k P h B) (hH : 0 ≤ H)
    (hh : 0 < h) (hB : 0 ≤ B) (hm : MeshPlan a d k P y J O φ w) :
    a.SmoothLabels ∧ d.SmoothLabels ∧ k.SmoothLabels := by
  obtain ⟨C,ha,hd,hk⟩ := ht.mass_lipschitz hH hh hB
  exact ⟨a.smooth_of_shape ha hm.kernel (w := w^5) (fun l => (hm.left l).2),
    d.smooth_of_shape hd hm.kernel (w := w^5) (fun i => (hm.right i).2),
    k.smooth_of_shape hk hm.kernel (w := 2*w) (fun r => (hm.stationary r).2.1)⟩

theorem balance_smooth {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H} {y : ν → ℝ} {J : Finset ι}
      {O : Finset κ} {φ : ℝ → ℝ} {w : ℝ},
      F.Valid γ (reference γ) c b → MeshPlan F.a F.d F.k F.P y J O φ w →
      F.a.SmoothLabels ∧ F.d.SmoothLabels ∧ F.k.SmoothLabels := by
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min 1 (η/11),by positivity,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F y J O φ w hv hm
  obtain ⟨hb₁,hη'⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have ht := (hu (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,by linarith⟩
    hv.motion hd hv.eq h₀).1
  exact ht.smooth_labels hH (Real.exp_pos _) hB.le hm

end Glass
