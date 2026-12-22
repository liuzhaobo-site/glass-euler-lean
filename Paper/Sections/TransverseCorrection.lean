import Paper.Sections.TransverseRate
import Paper.Sections.SweptCover
import Paper.Sections.FieldEvolution

/-! §9.3. The correction on any spatial set is paid by d and k mass
there. On covered sets the same swept bound holds for the correction
and the spatial generator after removing all a contributions. -/
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {γ H t B c b ω V : ℝ} {L N n : ℕ} {p : State}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {U : Path} {A : ℝ → GasMatrix} {v m : ℝ → Labels ι κ ν → ℝ}
    {R : ℝ → Labels ι κ ν → GasMatrix}

theorem transverse_integrable (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (ht : t ∈ Icc 0 H) :
    Integrable (fun x => bandDensity d.X d.m d.φ t x + bandDensity k.X k.m k.φ t x) := by
  have hd : Integrable (bandDensity d.X d.m d.φ t) :=
    integrable_finsetSum Finset.univ fun i _ => (d.label_spec ht i).2.2
  have hk : Integrable (bandDensity k.X k.m k.φ t) :=
    integrable_finsetSum Finset.univ fun r _ => (k.label_spec ht r).2.2
  exact hd.add hk

theorem BookMotion.transverse_correction (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (ht : t ∈ Icc 0 H) (S : Set ℝ) :
    |speedCorrection γ (bandsQ a d k t) (R t) S| ≤
      ∫ x in S, bandDensity d.X d.m d.φ t x + bandDensity k.X k.m k.φ t x := by
  rw [speedCorrection,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (transverse_integrable d k ht).integrableOn
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hm.transverse_rate hg ht x

theorem BookMotion.label_field (hm : BookMotion a d k γ p U A v m R)
    (ht : t ∈ Icc 0 H) (hb : bandsMass a d k t ≤ 2*V) (hv : 2*V ≤ 1)
    (e : Labels ι κ ν) : LabelField γ (R t e) := by
  obtain ⟨hl,hr⟩ := hm.fields ht hb
  rcases e with (l|i)|r
  · exact Or.inr ⟨-1,Or.inl rfl,_,Icc_subset_Icc_right hv (hl l),(hm.left t ht l).2⟩
  · exact Or.inr ⟨1,Or.inr rfl,_,Icc_subset_Icc_right hv (hr i),(hm.right t ht i).2⟩
  exact Or.inl (hm.fixed t ht r).1

theorem TrialRun.Valid.transverse_correction {F : TrialRun ι κ ν α n H}
    (hf : F.Valid γ p c b) (hg : 1 < γ) (ht : t ∈ Icc 0 H) (S : Set ℝ) :
    |speedCorrection γ (bandsQ F.a F.d F.k t) (F.R t) S| ≤
      ∫ x in S, bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x :=
  hf.motion.transverse_correction hg ht S

variable {F : MeshRun (Fin L) κ ν N n H}

theorem TrialRun.Valid.swept_correction (hf : F.Valid γ p c b) (hg : 1 < γ)
    (ht : t ∈ Icc 0 H) {S : Set ℝ} (hs : MeasurableSet S)
    (hcov : S ⊆ ⋃ l, Icc (F.a.X l t - 2*ω^4) (F.a.X l t + 2*ω^4)) :
    |speedCorrection γ (bandsQ F.a F.d F.k t) (F.R t) S| ≤
      sweptCost F.a F.d ω t + sweptCost F.a F.k ω t :=
  (hf.transverse_correction hg ht S).trans (swept_cover_pair F.a F.d F.k ht hs hcov)

theorem runR_transverse (ht : t ∈ Icc 0 H) (hR : ∀ e, ‖F.R t e‖ ≤ B) (x : ℝ) :
    ‖runR F t x - mixR (F.a.labelDensity t x) (fun l => F.R t (la l))‖ ≤
      B * (bandDensity F.d.X F.d.m F.d.φ t x + bandDensity F.k.X F.k.m F.k.φ t x) :=
  transverse_matrix F.a F.d F.k ht hR x

theorem runR_swept (ht : t ∈ Icc 0 H) (hB : 0 ≤ B) (hR : ∀ e, ‖F.R t e‖ ≤ B)
    {S : Set ℝ} (hs : MeasurableSet S)
    (hcov : S ⊆ ⋃ l, Icc (F.a.X l t - 2*ω^4) (F.a.X l t + 2*ω^4)) :
    (∫ x in S, ‖runR F t x - mixR (F.a.labelDensity t x) (fun l => F.R t (la l))‖) ≤
      B * (sweptCost F.a F.d ω t + sweptCost F.a F.k ω t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (swept_cover_pair F.a F.d F.k ht hs hcov) hB)
  rw [← integral_const_mul]
  have hi : Integrable (runR F t) :=
    integrable_finsetSum Finset.univ fun e _ =>
      (bandsQ_spec F.a F.d F.k ht e).2.2.smul_const (F.R t e)
  have hj : Integrable (fun x => mixR (F.a.labelDensity t x) (fun l => F.R t (la l))) :=
    integrable_finsetSum Finset.univ fun l _ => (F.a.label_spec ht l).2.2.smul_const (F.R t (la l))
  exact integral_mono (hi.sub hj).norm.integrableOn
    ((transverse_integrable F.d F.k ht).const_mul B).integrableOn (runR_transverse ht hR)

end Glass
