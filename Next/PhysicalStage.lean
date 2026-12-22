import Next.AdmissibleStage

open Set
namespace Glass

theorem physical_stage {γ : ℝ} (hg : 1 < γ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      {x u : ι → ℝ} (K J F : Finset ι) (q S s d σ : ι → ℝ)
      (a : ι → Fin 3) (p : ι → ℝ × ℝ × ℝ) {V T ε : ℝ},
    Monotone x → (∀ i j, i < j → x i = x j → u i < u j) →
    (∀ i ∈ K, u i = 0 ∨ u i = V) →
    (∀ i ∈ J, 0 < s i ∧ s i ≤ s₀ ∧ (d i = -1 ∨ d i = 1) ∧
      u i = d i * (acousticC γ (q i) (S i)*chi γ (s i))) →
    (∀ i ∈ F, i ∉ K ∧ i ∉ J ∧ (a i = 0 ∨ a i = 2) ∧ 0 < σ i ∧
      u i = fanSpeed γ (a i) (spaceWave γ (a i) (σ i) (p i))) →
    0 < ε → 0 < T →
    ∃ v : ι → ℝ, (∀ i ∈ K, v i = u i) ∧ (∀ i ∈ J, MiddleGap γ (q i) (S i) (s i) (d i) (v i)) ∧
      (∀ i ∈ F, PositiveSpeed γ (a i) (σ i) (p i) (v i) ∧
        fanSpeed γ (a i) (p i) < v i ∧ v i < u i) ∧
      (∀ i, |v i-u i| < ε) ∧ (∀ i j, u i < u j → v i < v j) ∧
      ((∀ t ∈ Ioc (0:ℝ) T, StrictMono (frontAt x v t)) ∨
      ∃ t ∈ Ioc (0:ℝ) T, (∀ s ∈ Ioo 0 t, StrictMono (frontAt x v s)) ∧
        Monotone (frontAt x v t) ∧
        (∃ i j, i < j ∧ frontAt x v t i = frontAt x v t j) ∧
        ∀ i j, i < j → frontAt x v t i = frontAt x v t j → i ⋖ j ∧ v j < v i) := by
  obtain ⟨s₀,hs₀,H⟩ := admissible_stage hg
  refine ⟨s₀,hs₀,?_⟩
  intro ι _ _ x u K J F q S s d σ a p V T ε hx hu hk hj hf he hT
  let lower (i : ι) := fanSpeed γ (a i) (p i)
  have h (i : ι) (hi : i ∈ F) : i ∉ K ∧ i ∉ J ∧ lower i < u i := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf i hi
    exact ⟨h₁,h₂,(positive_speed_lt hg h₃ h₄ (p i)).trans_eq h₅.symm⟩
  obtain ⟨v,hv,hs,hf',ht⟩ := H K J F q S s d lower hx hu hk hj h he hT
  refine ⟨v,hv,hs,?_,ht⟩
  intro i hi
  obtain ⟨hl,hr⟩ := hf' i hi
  exact ⟨fun _ => ⟨hl.le,(hr.trans_eq (hf i hi).2.2.2.2).le⟩,hl,hr⟩

end Glass

