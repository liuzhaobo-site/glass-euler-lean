import Paper.Defs.Euler
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A recurrence lemma for arbitrary classes of times, and the unique
location of a large jump detected in a separated pair of state balls.
No measurability of the classes is needed. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace Glass.JumpSign12

def Recurrent (A : Set ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t, ∃ u ∈ A, |s-u| ≤ ε * |s-t|

theorem recurrent_ae (A : Set ℝ) : ∀ᵐ t : ℝ, t ∈ A → Recurrent A t := by
  have h : ∀ᵐ t : ℝ, DifferentiableAt ℝ (infDist · A) t :=
    (lipschitz_infDist_pt A).ae_differentiableAt
  filter_upwards [h] with t ht hA
  have h₀ := infDist_zero_of_mem hA
  have hm : IsLocalMin (infDist · A) t := Eventually.of_forall fun _ => h₀.trans_le infDist_nonneg
  have hd : HasDerivAt (infDist · A) 0 t := hm.deriv_eq_zero ▸ ht.hasDerivAt
  intro ε hε
  filter_upwards [hd.isLittleO.def (half_pos hε)] with s hs
  by_cases he : s = t
  · exact ⟨t,hA,by rw [he,sub_self,abs_zero,mul_zero]⟩
  simp only [h₀,smul_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg infDist_nonneg] at hs
  obtain ⟨u,hu,hu'⟩ := (infDist_lt_iff (s := A) ⟨t,hA⟩).mp
    (hs.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.mpr (sub_ne_zero.mpr he))))
  exact ⟨u,hu,by simpa only [Real.dist_eq] using hu'.le⟩

theorem recurrent_all {ι : Type} [Countable ι] (A : ι → Set ℝ) :
    ∀ᵐ t : ℝ, ∀ i, t ∈ A i → Recurrent (A i) t := ae_all_iff.mpr fun i => recurrent_ae (A i)

variable {L T ε x y a b : ℝ} {u v : State} {f g : Profile} {U : Path}

def SplitAt (L a b ε : ℝ) (u v : State) (f : Profile) (x : ℝ) : Prop :=
  x ∈ Ioo a b ∧ ∀ᵐ z ∂dx L, z ∈ Ioo a b →
    (z < x → ‖f z-u‖ ≤ ε) ∧ (x < z → ‖f z-v‖ ≤ ε)

theorem SplitAt.lower (ha : 0 ≤ a) (hb : b ≤ L) (hf : Integrable f (dx L))
    (hg : Integrable g (dx L)) (h : SplitAt L a b ε u v f x) (h' : SplitAt L a b ε u v g y)
    (hxy : x ≤ y) : (y-x)*(‖u-v‖ - 2*ε) ≤ l1 L f g := by
  let D := ‖u-v‖ - 2*ε
  have hI : Ioo x y ⊆ Ioo 0 L := Ioo_subset_Ioo (ha.trans h.1.1.le) (h'.1.2.le.trans hb)
  have hμ : (dx L).restrict (Ioo x y) = volume.restrict (Ioo x y) := by
    rw [dx,Measure.restrict_restrict measurableSet_Ioo,inter_eq_self_of_subset_left hI]
  have he : (∫ z in Ioo x y, D ∂dx L) = (y-x)*D := by
    rw [hμ,setIntegral_const,Real.volume_real_Ioo_of_le hxy,smul_eq_mul]
  have : IsFiniteMeasure (dx L) := by unfold dx; infer_instance
  change (y-x)*D ≤ _
  rw [← he]
  refine le_trans (integral_mono_ae (integrable_const D) ((hf.sub hg).norm.integrableOn) ?_) ?_
  · filter_upwards [ae_restrict_of_ae h.2,ae_restrict_of_ae h'.2,ae_restrict_mem measurableSet_Ioo]
      with z hz hz' hi
    have hc : z ∈ Ioo a b := ⟨h.1.1.trans hi.1, hi.2.trans h'.1.2⟩
    have hgu : ‖u-g z‖ ≤ ε := by rw [norm_sub_rev]; exact (hz' hc).1 hi.2
    have hfv := (hz hc).2 hi.1
    change ‖u-v‖ - 2*ε ≤ ‖f z-g z‖
    have h₁ := dist_triangle u (g z) v
    have h₂ := dist_triangle (g z) (f z) v
    simp only [dist_eq_norm] at h₁ h₂
    rw [norm_sub_rev (g z) (f z)] at h₂
    linarith only [hgu,hfv,h₁,h₂]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm

theorem SplitAt.control (ha : 0 ≤ a) (hb : b ≤ L) (hf : Integrable f (dx L))
    (hg : Integrable g (dx L)) (h : SplitAt L a b ε u v f x) (h' : SplitAt L a b ε u v g y) :
    |x-y| *(‖u-v‖ - 2*ε) ≤ l1 L f g := by
  rcases le_total x y with hxy|hxy
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.lower ha hb hf hg h' hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  refine (h'.lower ha hb hg hf h hxy).trans_eq ?_
  unfold l1
  exact integral_congr_ae (Eventually.of_forall fun _ => norm_sub_rev _ _)

def splitTimes (L T a b ε : ℝ) (u v : State) (U : Path) : Set ℝ :=
  {t | t ∈ Icc 0 T ∧ ∃ x, SplitAt L a b ε u v (U t) x}

theorem split_curve (ha : 0 ≤ a) (hb : b ≤ L) (hsep : 2*ε < ‖u-v‖)
    (hU : TimeLip L T U) :
    ∃ (Y : ℝ → ℝ) (D : ℝ≥0), LipschitzWith D Y ∧
      ∀ t ∈ Icc 0 T, ∀ x, SplitAt L a b ε u v (U t) x → Y t = x := by
  obtain ⟨hi,C,hC,h⟩ := hU
  let A := splitTimes L T a b ε u v U
  have hchoose : ∀ t, ∃ x, t ∈ A → SplitAt L a b ε u v (U t) x := by
    intro t
    by_cases ht : t ∈ A
    · obtain ⟨x,hx⟩ := ht.2
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun ht' => (ht ht').elim⟩
  choose Y hY using hchoose
  have hpos := sub_pos.mpr hsep
  let D : ℝ≥0 := ⟨C/(‖u-v‖ - 2*ε),div_nonneg hC hpos.le⟩
  have hl : LipschitzOnWith D Y A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    rw [Real.dist_eq,Real.dist_eq]
    change _ ≤ C/(‖u-v‖ - 2*ε)*_
    rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
    exact ((hY t ht).control ha hb (hi _ ht.1) (hi _ hs.1) (hY s hs)).trans (h s hs.1 t ht.1)
  obtain ⟨G,hG,he⟩ := hl.extend_real
  refine ⟨G,D,hG,?_⟩
  intro t ht x hx
  have hA : t ∈ A := ⟨ht,x,hx⟩
  rw [← he hA]
  have hle := (hY t hA).control ha hb (hi _ ht) (hi _ ht) hx
  simp only [l1,sub_self,norm_zero,integral_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left hle hpos))

end Glass.JumpSign12
