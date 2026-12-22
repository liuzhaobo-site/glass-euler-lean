import Next.BranchFlow

/-! §§7–8. Extend the state family constantly outside the slab for measurability. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

theorem Solves.extend (h : Solves γ H₀ hw A u) (hH : 0 ≤ H) :
    ∃ v, Solves γ H₀ hw A v ∧ Continuous (Function.uncurry v) ∧
      ∀ p, EqOn (v p) (u p) (Icc 0 H) := by
  let clamp := fun t : ℝ => max 0 (min H t)
  let v := fun p t => u p (clamp t)
  have he (p) : EqOn (v p) (u p) (Icc 0 H) := by
    intro t ht
    simp only [v,clamp,min_eq_right ht.2,max_eq_right ht.1]
  have hc : Continuous (Function.uncurry v) := by
    apply h.cont.comp_continuous (f := fun q : Branch c b σ × ℝ => (q.1,clamp q.2))
    · exact continuous_fst.prodMk
        (continuous_const.max (continuous_const.min continuous_snd))
    exact fun q => ⟨mem_univ _,le_max_left _ _,max_le hH (min_le_left _ _)⟩
  refine ⟨v,⟨fun p => (he p (left_mem_Icc.mpr hH)).trans (h.initial p),
    hc.continuousOn,?_,?_,?_⟩,hc,he⟩
  · intro p
    obtain ⟨M,hM⟩ := h.lip p
    refine ⟨M,?_⟩
    intro s hs t ht
    rw [he p hs,he p ht]
    exact hM hs ht
  · intro j p
    exact (h.step j p).congr hw.1 ((he p).mono
      (Icc_subset_Icc (launchTime_mem hw.1 j).1 (launchEnd_spec hw.1 j).2.2))
  · exact fun p w h₀ ha hd => (he p).trans (h.unique p w h₀ ha hd)

end Glass.LeafTable
