import Paper.Sections.InterpError
import Paper.Sections.MiddleEssential

open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n k : ℕ} {A c b η : ℝ}

theorem variation_means (hn : 0 < n) (f : ℝ → E) :
    ENNReal.ofReal (∑ i, ‖meanJumps (midSamples n f) i‖) ≤
      ⨅ g : {g : ℝ → E // f =ᵐ[dx 1] g}, eVariationOn g.val (Ioo 0 1) := by
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) (mid_essential (N := n+1) (by omega) f)
  refine Finset.sum_bij (fun (i : Fin n) _ => i.val+1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro i hi
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp hi
    exact ⟨⟨i-1,by omega⟩,Finset.mem_univ _,by simp;omega⟩
  · intro i _
    simp [midDelta,midSamples,meanJumps]

theorem trace_mesh (hn : 0 < n) (ha : 0 ≤ A) (hc : 0 < c) (hb : 0 < b)
    (hsmall : A*c^3 ≤ 1) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < k ∧ 0 < meshWidth n k ∧ meshWidth n k < η ∧
      ∀ f : ℝ → E,
        (⨅ g : {g : ℝ → E // f =ᵐ[dx 1] g}, eVariationOn g.val (Ioo 0 1)) ≤
          ENNReal.ofReal (A*c^5*b^7) →
        BaseWeights n k c b (meshWeights k c b (meanJumps (midSamples n f))) := by
  obtain ⟨k₀,h⟩ := mesh_of_trace (E := E) n hc hb hsmall hη
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h k hk
  exact ⟨h₁,h₂,h₃,fun f hf => h₄ _ ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((variation_means hn f).trans hf))⟩

end Glass
