import Paper.Sections.Reconstruction
import Paper.Sections.ReconstructionUnique
import Paper.Sections.ReconstructionBound
import Paper.Sections.MixIntegral

open Set MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
set_option backward.isDefEq.respectTransparency false

/-- The spatial part of (7.3). The radius and constant are fixed before
the label set, the shapes, and the total mass. -/
theorem spatial_reconstruction {γ : ℝ} (hg : 1 < γ) (P : GasMatrix) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {ι : Type} [Fintype ι] (q : ι → ℝ → ℝ) (R : ι → GasMatrix),
    (∀ i, LabelField γ (R i)) → (∀ i, Continuous (q i)) →
    (∀ i x, 0 ≤ q i x) → (∀ i, Integrable (q i)) →
    ∀ V : ℝ, (∑ i, ∫ x, q i x) ≤ 2 * V → V ≤ c →
    ∀ a u b : ℝ, 0 < a → 0 < b → ‖triGroup a u b - P‖ ≤ 1 →
    ∃ Z : ℝ → GasMatrix,
      (∀ x, ∃ h v w, 0 < h ∧ 0 < w ∧ Z x = triGroup h v w) ∧
      (∀ x, HasDerivAt Z (Z x * mixR (fun i => q i x) R) x) ∧
      (∫ y in Ioo (0:ℝ) 1, Z y) = triGroup a u b ∧
      (∀ x, ‖Z x - triGroup a u b‖ ≤ C * V) ∧
      ∀ W : ℝ → GasMatrix,
        (∀ x, HasDerivAt W (W x * mixR (fun i => q i x) R) x) →
        (∫ y in Ioo (0:ℝ) 1, W y) = triGroup a u b → W = Z := by
  obtain ⟨K,hK,hbound⟩ := label_bounds hg
  refine ⟨(1/2)/(2*K),4*(‖P‖+1)*K, by positivity, by positivity, ?_⟩
  intro ι inst q R hr hc hn hi V hv hs a u b ha hb hp
  have hri := fun i => hbound _ (hr i)
  obtain ⟨hI,hL⟩ := mix_integral q R hn hi hK (fun i => (hri i).1) hv
  obtain ⟨r,t,s,cr,ct,cs,he⟩ := mix_triangular q R hc (fun i => (hri i).2)
  obtain ⟨h,v,w,hpos,hd,hm⟩ := reconstruct_exists cr ct cs (u := u) ha hb
  let Z := fun x => triGroup (h x) (v x) (w x)
  have hx : ∀ x, HasDerivAt Z (Z x * mixR (fun i => q i x) R) x := by
    intro x
    rw [he]
    exact hd x
  refine ⟨Z, fun x => ⟨_,_,_,(hpos x).1,(hpos x).2,rfl⟩,hx,hm,?_,
    fun W hw hwm => reconstruct_unique ha hb hpos hx hm hw hwm⟩
  have hsmall : 2*K*V ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*K)).mp hs
  have hcont : Continuous (fun x => mixR (fun i => q i x) R) :=
    continuous_finsetSum _ (fun i _ => (hc i).smul continuous_const)
  have hA : ‖triGroup a u b‖ ≤ ‖P‖ + 1 := by
    linarith [norm_sub_norm_le (triGroup a u b) P]
  intro x
  apply (reconstruct_bound hx hcont hI hL hsmall hm x).trans
  have hδ : 0 ≤ 2*K*V := (integral_nonneg (fun _ => norm_nonneg _)).trans hL
  calc
    _ ≤ 2 * (‖P‖+1) * (2*K*V) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hδ
    _ = _ := by ring

end Glass
