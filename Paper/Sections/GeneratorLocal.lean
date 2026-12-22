import Paper.Sections.FieldLipschitz
import Paper.Sections.GeneratorPieces

/-! §8.4. The actual generators have one global choice of representatives
for the spatial coefficient. No cut times are needed in the variation bound. -/
open Set
open scoped Matrix.Norms.Operator NNReal
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ : ℝ → ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {p : State}

theorem MeshGenerators.local_mix (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (he : MeshGenerators γ F H₀ S)
    (ha : F.a.SmoothLabels) (hd : F.d.SmoothLabels) (hk : F.k.SmoothLabels) :
    LocalMix H (bandsQ F.a F.d F.k) F.R := by
  choose B hB using he.lipschitz hg hc hm ha hd
  choose K hK using fun i => isCompact_Icc.exists_bound_of_continuousOn (hB i).continuousOn
  refine GeneratorPieces.localMix ?_ ha hd hk
  refine ⟨∅,∑ i, (B i : ℝ),∑ i, |K i|,by positivity,by positivity,?_⟩
  intro s hs t ht _ _
  refine ⟨F.R s,F.R t,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro i
    exact ((hK i s hs).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  · intro i
    rw [← dist_eq_norm]
    exact ((hB i).dist_le_mul s hs t ht).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => (B j : ℝ))
        (fun j _ => (B j).coe_nonneg) (Finset.mem_univ i)) dist_nonneg)

end Glass
