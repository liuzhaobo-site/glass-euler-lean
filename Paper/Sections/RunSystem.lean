import Paper.Sections.TrialRun
import Paper.Sections.TransportEstimate
import Paper.Sections.BookSystem
import Paper.Sections.Motion
import Paper.Sections.Stop

/-! §§8–9. Supply the system and sign inputs for finite transport trials
directly from the allocation data, uniformly in the number of generations. -/
open Set
namespace Glass

theorem BookMotion.trialSigns {γ H : ℝ} {p : State}
    {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}
    (hm : BookMotion a d k γ p U A v m R)
    (hb : bandsMass a d k H ≤ 1/2)
    (hs : ∀ t ∈ Icc 0 H, (∀ l, 0 ≤ v t (la l)) ∧ ∀ i, v t (ld i) ≤ 0) :
    TrialSigns γ v R H := by
  intro t ht n
  have htH := right_mem_Icc.mpr (ht.1.trans ht.2)
  have h := (bandsMass_mono a d k ht htH ht.2).trans hb
  have hf := hm.fields ht (h.trans_eq (by norm_num : (1:ℝ)/2 = 2*(1/4)))
  rcases n with (l|i)|r
  · refine Or.inr ⟨1,Or.inr rfl,?_,_,?_,(hm.left t ht l).2⟩
    · simpa only [one_mul,la] using (hs t ht).1 l
    · norm_num at hf
      exact hf.1 l
  · refine Or.inr ⟨-1,Or.inl rfl,?_,m t (ld i),?_,?_⟩
    · simpa only [neg_one_mul,neg_nonneg,ld] using (hs t ht).2 i
    · norm_num at hf
      exact hf.2 i
    · rw [neg_neg]
      exact (hm.right t ht i).2
  exact Or.inl (hm.fixed t ht r).2

theorem run_system {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      TrialSystem γ H (11*b) D (reference γ) F.U F.A (bandsQ F.a F.d F.k) F.v F.R ∧
      TrialSigns γ F.v F.R H := by
  obtain ⟨η,_,D,hη,_,hD,hr⟩ := refined hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min (η/11) (1/44),D,by positivity,hD,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F hv hs
  obtain ⟨hη',hb'⟩ := le_min_iff.mp hb.2
  have hb₀ := hb.1.le
  have h₀ := (hv.init.bounds ⟨hb₀,by linarith only [hb']⟩ hc.2).2
  norm_num at h₀
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  obtain ⟨hmax,_,hk⟩ := hr (11*b) ⟨by positivity,by linarith only [hη']⟩
    hv.motion data hv.eq h₀
  refine ⟨hv.motion.finalSystem hg hH hmax ?_,
    hv.motion.trialSigns (hmax.trans (by linarith only [hb'])) hs⟩
  have ht := left_mem_Icc.mpr hH
  have hi : (∑ l, F.a.m l 0) ≤ 1 := by
    have he : F.a.total 0 = ∑ l, F.a.m l 0 := by simp [TrialBand.total,runningMass]
    unfold bandsMass at h₀
    linarith only [he,h₀,hb',F.d.nonneg_total ht,F.k.nonneg_total ht]
  exact (hk hv.init.1).trans (mul_le_of_le_one_right (by positivity) hi)

end Glass
