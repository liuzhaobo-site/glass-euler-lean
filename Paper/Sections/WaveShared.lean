import Paper.Sections.SweptCount
import Paper.Sections.WaveMotion
import Paper.Sections.FieldEvolution

/-! §§7–8. The actual number of slots and the wave velocity law imply
the size and equal-derivative clauses of SharedSpeed at fine precision. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Glass

theorem wave_shared {H : ℝ} {H₀ : ℝ → ℝ} (hH : 0 ≤ H) (hc : IsCutProfile H₀) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ} {γ : ℝ} {F : MeshRun (Fin L) κ ν N n H}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {z : Slot J (n+1) (Fin (10*N))},
      F.Seeded J z tag →
      (↥J ≃ Fin (10*N) × Fin ⌈H/meshWidth 0 N⌉₊) →
      Monotone (fun i => F.a.X i 0) → WaveMotion γ F H₀ →
      (∀ᵐ t ∂dx H, CenterFlow F t) → SharedSpeed F.a H₀ (meshWidth 0 N) := by
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hl : Tendsto (fun N : ℕ => (5/4)*(H+2)*meshWidth 0 N) atTop (𝓝 0) := by
    simpa using hw.const_mul ((5/4)*(H+2))
  filter_upwards [eventually_ge_atTop (n+1),
    hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with N hN hsmall
  intro κ ν _ _ L γ F J tag z hs e hsort hm hf
  have hp : 0 < meshWidth 0 N := mesh_width_pos _ (by omega)
  refine ⟨hsort,?_,?_⟩
  · rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (swept_card_bound hH hN (hs.swept_card e).le)
      hp.le).trans hsmall.le
  · unfold dx at hf
    rw [restrict_Ioo_eq_restrict_Icc (b := H)] at hf
    intro i j
    filter_upwards [hm,hf] with t ht hd
    intro hij
    have hii := (group_equivalence hc hp (fun l => F.a.X l 0) t).refl i
    exact (hd.1 j).deriv.trans ((ht i ⟨j,hij⟩).trans
      ((ht i ⟨i,hii⟩).symm.trans (hd.1 i).deriv.symm))

end Glass
