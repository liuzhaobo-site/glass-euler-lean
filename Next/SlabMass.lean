import Next.SlabProfile

open Real Set
open scoped ContDiff
namespace Glass

theorem rowGas_smooth (γ : ℝ) : ContDiff ℝ ∞ (rowGas γ) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      triple (gasTau γ p.1 p.2.2) p.2.1 (exp p.1)) := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact ((contDiff_snd.snd.sub contDiff_fst).div_const γ).exp
    · exact contDiff_snd.fst
    · exact contDiff_fst.exp
  exact (conserved_smooth γ).comp ht

/-- Both physical and auxiliary fronts pay for the actual change of
conserved state, uniformly over all rows in the same compact set. -/
theorem slab_mass {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : SlabData) {δ A B S : ℝ},
      (∀ i : Fin b.m, (b.f i).OnRow γ δ S K (b.p i.val) (b.p (i.val+1)) (b.s i)) →
      (∑ i, (b.f i).physicalMass) ≤ A → (∑ i, (b.f i).extra) ≤ B →
      (∑ i : Fin b.m, ‖slabState γ b (i.val+1) - slabState γ b i.val‖) ≤ C*(A+B) := by
  have hu : ContDiff ℝ 1 (rowGas γ) := (rowGas_smooth γ).of_le (by decide)
  obtain ⟨D,hD⟩ := hu.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  obtain ⟨W,hW,hw⟩ := wave_magnitude hg hK
  let C := (D:ℝ)*(W+1)+1
  have hC : 0 < C := by unfold C; positivity
  have h₁ : (D:ℝ)*W ≤ C := by unfold C; linarith only [D.coe_nonneg]
  have h₂ : (D:ℝ) ≤ C := by unfold C; linarith only [mul_nonneg D.coe_nonneg hW.le]
  refine ⟨C,hC,?_⟩
  intro b δ A B S hf ha hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add ha hb) hC.le)
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hf i
  unfold slabState
  cases he : b.f i with
  | wave p j σ =>
    rw [he] at hi
    obtain ⟨_,hq,hp,hr,hσ,_⟩ := hi
    rw [hq,SliceFront.physicalMass,SliceFront.extra,add_zero]
    refine (hD.norm_sub_le hr hp).trans ?_
    refine (mul_le_mul_of_nonneg_left (hw j _ hp σ hσ) D.coe_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  | auxiliary e =>
    rw [he] at hi
    obtain ⟨hp,hq,hjump,_⟩ := hi
    rw [SliceFront.physicalMass,SliceFront.extra,zero_add,← hjump]
    exact (hD.norm_sub_le hq hp).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

end Glass
