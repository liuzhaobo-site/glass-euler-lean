import Paper.Sections.SliceLipschitz
import Paper.Sections.SameFamily

/-! §9.3. Time regularity of the actual coefficient of the spatial ODE.
At fixed precision the cut weights are smooth and all masses are
Lipschitz. The conclusion does not require continuity of the velocities. -/
open Set
open scoped NNReal Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ : ℝ → ℝ} {L N n : ℕ} {κ ν : Type}
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {p : State}

private theorem shock_path_lip (hg : 1 < γ) {ε : ℝ} {f : ℝ → ℝ} {R : ℝ → GasMatrix}
    {B : ℝ≥0} (hf : LipschitzOnWith B f (Icc 0 H))
    (he : ∀ t ∈ Icc 0 H, R t = shockField γ ε (f t)) :
    ∃ C : ℝ≥0, LipschitzOnWith C R (Icc 0 H) := by
  have hl := ((shockField_smooth hg ε).of_le (show 1 ≤ _ by simp)).locallyLipschitz
  obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hf.continuousOn) hl.locallyLipschitzOn
  refine ⟨A*B,?_⟩
  intro s hs t ht
  rw [he s hs,he t ht]
  exact hA.comp hf (mapsTo_image f _) hs ht

theorem TrialBand.SmoothLabels.blend_lip {a : TrialBand (Fin L) .a H}
    (ha : a.SmoothLabels) (hc : IsCutProfile H₀) (w : ℝ) (l : Fin L) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t =>
      blendMass (groupWeight H₀ w (fun i => a.X i 0) t) (fun i => a.m i t) l) (Icc 0 H) := by
  let q := groupWeight H₀ w (fun i => a.X i 0)
  have hu (i : Fin L) : ∃ B : ℝ≥0,
      LipschitzOnWith B (fun t => q t l i * a.m i t) (Icc 0 H) := by
    obtain ⟨K,hK⟩ := ha.mass i
    obtain ⟨A,hA⟩ := (groupWeight_smooth hc w (fun j => a.X j 0) l i).contDiffOn.exists_lipschitzOnWith
      (by simp) (convex_Icc (0:ℝ) H) isCompact_Icc
    exact compact_slice_smul hA hK
  choose B hB using hu
  exact ⟨∑ i, B i,slice_sum_lip (f := fun i t => q t l i * a.m i t) hB⟩

variable [Fintype κ] [Fintype ν]

theorem MeshGenerators.lipschitz (he : MeshGenerators γ F H₀ S)
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ha : F.a.SmoothLabels) (hd : F.d.SmoothLabels) :
    ∀ e, ∃ B : ℝ≥0, LipschitzOnWith B (fun t => F.R t e) (Icc 0 H) := by
  intro e
  rcases e with (l|i)|r
  · obtain ⟨K,hK⟩ := ha.blend_lip hc (meshWidth 0 N) l
    exact shock_path_lip hg hK (fun t ht => he.left t ht l)
  · by_cases hi : i ∈ S
    · obtain ⟨K,hK⟩ := hd.mass i
      exact shock_path_lip hg (ε := 1) hK (fun t ht => by
        simpa only [ld,ite_eq_left hi] using he.right t ht i)
    refine ⟨0,?_⟩
    intro s hs t ht
    change edist (F.R s (ld i)) (F.R t (ld i)) ≤ _
    rw [he.right s hs,he.right t ht,ite_eq_right hi,ite_eq_right hi,edist_self]
    exact bot_le
  · refine ⟨0,?_⟩
    intro s hs t ht
    change edist (F.R s (lk r)) (F.R t (lk r)) ≤ _
    rw [(hm.fixed s hs r).1,(hm.fixed t ht r).1,edist_self]
    exact bot_le

theorem field_lipschitz (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (he : MeshGenerators γ F H₀ S)
    (ha : F.a.SmoothLabels) (hd : F.d.SmoothLabels) (hk : F.k.SmoothLabels) :
    ∃ J : ℝ≥0, ∀ x, LipschitzOnWith J
      (fun t => mixR (fun e => bandsQ F.a F.d F.k t e x) (F.R t)) (Icc 0 H) :=
  slice_lipschitz ha hd hk (he.lipschitz hg hc hm ha hd)

end Glass
