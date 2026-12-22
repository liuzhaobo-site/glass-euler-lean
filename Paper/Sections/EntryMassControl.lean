import Paper.Sections.TrialRun
import Paper.Sections.Motion
import Paper.Sections.Stop

/-! §9.1. From any entry time on, an acoustic a-label carries at most
twice its entry mass. The threshold is independent of the entry times,
the finite sets of labels and the number of generations. -/
open Set Real
namespace Glass

theorem entry_mass_control {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
    ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → F.a.m l t ≤ 2 * F.a.m l s := by
  obtain ⟨η,_,K,_,hη,_,hK,_,hu⟩ := total hg (show reference γ 1 = 0 from rfl) hH
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨min 1 (min (η/11) (log 2 / (11*K))),by positivity,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F hv l s t hs ht hst
  obtain ⟨hb₁,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hbη,hbK⟩ := le_min_iff.mp hb'
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  have hV : 11*b ∈ Icc (0:ℝ) η := ⟨by linarith only [hb.1],by linarith only [hbη]⟩
  have hm := (hu _ hV hv.motion data hv.eq h₀).1
  have he : exp (K*(11*b)) ≤ 2 := by
    have hle := (le_div_iff₀ (by positivity : 0 < 11*K)).mp hbK
    exact (exp_le_exp.mpr (by linarith only [hle] : K*(11*b) ≤ log 2)).trans_eq
      (exp_log (by norm_num))
  exact (hm.principalA l s t hs.1 hst ht.2).1.trans
    (mul_le_mul_of_nonneg_right he (F.a.pos l s hs))

end Glass
