import Paper.Sections.RateIntegral
import Paper.Sections.EntryMassControl

/-! §9.3. Uniform quadratic estimate for the actual allocations.
The strength bound may be zero and does not depend on the label counts. -/
open MeasureTheory Set
namespace Glass

variable {γ H : ℝ} {p : State}

theorem quadratic_rate_budget (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ V ∈ Icc (0:ℝ) η,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
      {P : ℝ → ℝ → CrossingBook ι κ ν}
      {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
      {R : ℝ → Labels ι κ ν → GasMatrix},
      BookMotion a d k γ p U A v m R → TrialData a d k P →
      BookEquations a d k P γ U v R → bandsMass a d k 0 ≤ V →
      (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => (P t x).rate e)) ∧
      IntegrableOn (rateTotal P) (Icc 0 H) ∧
      (∫ t in Icc 0 H, rateTotal P t) ≤ K * V^2 := by
  let h := stateMatrix γ p 0 0
  have hh : 0 < h := Real.exp_pos _
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg hp hH
  refine ⟨η,24 * spendCoeff h B,hη,by unfold spendCoeff; positivity,?_⟩
  intro V hv ι κ ν _ _ _ a d k P U A v m R hm hd he hi
  obtain ⟨ht,hb,_⟩ := hu V hv hm hd he hi
  exact ht.rate_integral hb.bands hh hB.le

theorem rate_total (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
      (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ e, Integrable (fun x => (F.P t x).rate e)) ∧
      IntegrableOn (rateTotal F.P) (Icc 0 H) ∧
      (∫ t in Icc 0 H, rateTotal F.P t) ≤ K * (bandsMass F.a F.d F.k 0)^2 := by
  obtain ⟨η,K,hη,hK,hu⟩ := quadratic_rate_budget hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min 1 (η/11),K,by positivity,hK,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F hv
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  have ht := left_mem_Icc.mpr hH
  have hV : bandsMass F.a F.d F.k 0 ∈ Icc (0:ℝ) η := ⟨add_nonneg
    (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht)) (F.k.nonneg_total ht),
    h₀.trans (by linarith only [hbη])⟩
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  exact hu _ hV hv.motion hd hv.eq le_rfl

end Glass
