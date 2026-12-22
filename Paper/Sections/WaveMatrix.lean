import Paper.Sections.WaveDensity
import Paper.Sections.TransverseCorrection

/-! §9.3. Split the spatial generator inside one moving envelope. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem wave_matrix {B : ℝ} (hc : IsCutProfile H₀)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) (ht : t ∈ Icc 0 H)
    (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (hg : MeshGaps F H₀ S)
    (hφ : IsLeafKernel φ) (hf : ∀ i, F.a.φ i = leafShape φ ((meshWidth 0 N)^5))
    (hR : ∀ e, ‖F.R t e‖ ≤ B) (l : Fin L) (R₀ : GasMatrix)
    {x : ℝ} (hx : x ∈ Icc (waveLeft F.a H₀ (meshWidth 0 N) t l)
      (waveRight F.a H₀ (meshWidth 0 N) t l)) :
    let I := waveGroup F.a H₀ (meshWidth 0 N) t l
    ‖runR F t x - (∑ i : I, F.a.labelDensity t x i) • R₀‖ ≤
      B * (bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) +
        ∑ i : I, F.a.labelDensity t x i * ‖F.R t (la i) - R₀‖ := by
  intro I
  obtain ⟨i,j,hi,hj,_⟩ := wave_edges hc hw.1 F.a t l
  rw [hi,hj] at hx
  let P := fun k => 0 < groupWeight H₀ (meshWidth 0 N) (fun r => F.a.X r 0) t l k
  let T := Finset.univ.filter P
  have hT (k) : k ∈ T ↔ P k := by simp [T]
  have he : mixR (F.a.labelDensity t x) (fun k => F.R t (la k)) =
      ∑ k : I, F.a.labelDensity t x k • F.R t (la k) := by
    unfold mixR
    refine Eq.trans (Finset.sum_subset T.subset_univ ?_).symm
      (Finset.sum_subtype T hT (fun k => F.a.labelDensity t x k • F.R t (la k)))
    intro k _ hn
    rw [hg.wave_exclusion hc hw hs ht hφ hf i j hx (mt (hT k).mpr hn),zero_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (runR_transverse ht hR x) ?_)
  rw [he,Finset.sum_smul,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (F.a.density_pos ht x _)]

end Glass
