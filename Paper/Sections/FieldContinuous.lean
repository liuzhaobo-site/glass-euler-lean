import Paper.Sections.FieldEvolution
import Paper.Sections.SourceSplit

/-! §9.3. Spatial continuity on a time slice where the field evolution
holds. The derivatives of label strengths need only exist at that time. -/
open Set
open scoped Matrix.Norms.Operator Classical ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {H₀ φ : ℝ → ℝ} {S : Finset κ} {F : MeshRun (Fin L) κ ν N n H}
    {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {p : State}

private theorem blend_column_continuous {ι : Type} [Fintype ι]
    (γ ε : ℝ) (P : ι → ι → ℝ) (ψ : ι → ℝ → ℝ) (m : ι → ℝ)
    (l : ι) (hψ : ∀ i, Continuous (ψ i)) :
    Continuous (blendColumn γ ε P ψ m l) := by
  refine ((hψ l).smul continuous_const).add (continuous_finsetSum _ fun i _ => ?_)
  exact ((continuous_const.mul (hψ i)).mul continuous_const).smul continuous_const

omit [Fintype ν] in
theorem baseDensity_continuous (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) (t : ℝ) (e : Labels (Fin L) κ ν) :
    Continuous (baseDensity γ F H₀ S t e) := by
  rcases e with (l|i)|r
  · exact blend_column_continuous _ _ _ (fun j x => F.a.φ j (x-F.a.X j t)) _ l
      (fun j => (F.a.shape j).comp (continuous_id.sub continuous_const))
  · by_cases hi : i ∈ S
    · simp only [baseDensity,Sum.elim_inl,Sum.elim_inr,hi,ite_true]
      exact blend_column_continuous _ _ _ _ _ i
        (fun j => (F.d.shape j).comp (continuous_id.sub continuous_const))
    · simp only [baseDensity,Sum.elim_inl,Sum.elim_inr,hi,ite_false]
      exact ((F.d.shape i).comp (continuous_id.sub continuous_const)).smul continuous_const
  · exact ((F.k.shape r).comp (continuous_id.sub continuous_const)).smul continuous_const

theorem runPhi_smooth (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N)) (t : ℝ) :
    ContDiff ℝ ∞ (runPhi F t) := by
  have hs (e : Labels (Fin L) κ ν) : ContDiff ℝ ∞ (bandsQ F.a F.d F.k t e) := by
    rcases e with (l|i)|r
    · change ContDiff ℝ ∞ (fun x => F.a.m l t * F.a.φ l (x-F.a.X l t))
      rw [(hp.left l).2]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
    · change ContDiff ℝ ∞ (fun x => F.d.m i t * F.d.φ i (x-F.d.X i t))
      rw [(hp.right i).2]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
    · change ContDiff ℝ ∞ (fun x => F.k.m r t * F.k.φ r (x-F.k.X r t))
      rw [(hp.stationary r).2.1]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
  exact ContDiff.sum (fun e _ => (contDiff_const.mul (hs e)).smul contDiff_const)

theorem field_continuous (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N))
    (ht : t ∈ Icc 0 H) (H₀ : ℝ → ℝ) (S : Finset κ) :
    Continuous (matrixSpace (runPhi F) t) ∧
    Continuous (fun x => (∑ e, spaceRate F.P e t • baseDensity γ F H₀ S t e x) +
      ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l) := by
  refine ⟨(runPhi_smooth (F := F) hp t).continuous_deriv (by simp),?_⟩
  apply Continuous.add
  · exact continuous_finsetSum _ fun e _ =>
      (baseDensity_continuous γ F H₀ S t e).const_smul (spaceRate F.P e t)
  · exact continuous_finsetSum _ fun l _ => (F.a.label_spec ht l).1.smul continuous_const

theorem continuous_time_field (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N))
    (hr : MeshGenerators γ F H₀ S) (ht : t ∈ Ioo 0 H)
    (hm : MassFlow F t) (hv : CenterFlow F t) :
    Continuous (matrixTime (runR F) t) := by
  obtain ⟨hΦ,hD⟩ := field_continuous (γ := γ) (F := F) hp (Ioo_subset_Icc_self ht) H₀ S
  exact (hD.sub hΦ).congr fun x =>
    (eq_sub_of_add_eq (field_evolution hg hc hb hp hr ht hm hv x).2.2).symm

end Glass
