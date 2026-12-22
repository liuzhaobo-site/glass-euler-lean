import Paper.Sections.CellCorrection

/-! §9.3. A uniform cubic cut budget in terms of the actual initial
mass, including a zero budget when that mass vanishes. The estimate
does not require the position or mass update to be at a fixed point. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ : ℝ → ℝ}

theorem cut_budget (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν α : Type} [Fintype κ] [Fintype ν] {L n : ℕ}
      {F : TrialRun (Fin L) κ ν α n H}, F.Valid γ (reference γ) c b → ∀ N : ℕ,
    let f := cutSpeedSum γ (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0))
      (fun s i => F.a.m i s)
    IntegrableOn f (Ioo 0 H) ∧ (∀ t ∈ Icc 0 H, 0 ≤ f t) ∧
      (∫ t in Ioo 0 H, f t) ≤ C * (bandsMass F.a F.d F.k 0)^3 := by
  obtain ⟨η,_,C,hη,_,hC,hbnd⟩ := cutBound hg (show reference γ 1 = 0 from rfl) hH hc
  refine ⟨min 1 (η/11),C,by positivity,hC,?_⟩
  intro b hb c hc' κ ν α _ _ L n F hv N f
  let V := bandsMass F.a F.d F.k 0
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc'.2).2
  norm_num at h₀
  have ht := left_mem_Icc.mpr hH
  have hV : 0 ≤ V := add_nonneg
    (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht)) (F.k.nonneg_total ht)
  have hsmall : V ∈ Icc (0:ℝ) η := ⟨hV,h₀.trans (by linarith only [hbη])⟩
  have hn (t : ℝ) (ht' : t ∈ Icc 0 H) : 0 ≤ f t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (F.a.pos i t ht') (norm_nonneg _)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hf : f = fun _ => 0 := by
      funext t
      simp [f,hN,meshWidth,cutSpeedSum,blendMass,groupWeight,cutArray,cutWeight]
    refine ⟨?_,hn,?_⟩
    · rw [hf]
      exact integrable_zero _ _ _
    simp only [hf,integral_zero]
    exact mul_nonneg hC.le (pow_nonneg hV _)
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have hw : 0 < meshWidth 0 N := by unfold meshWidth; positivity
  obtain ⟨_,hi,he,_⟩ := hbnd V hsmall hv.motion hd hv.eq le_rfl _ hw
  exact ⟨hi,hn,he⟩

end Glass
