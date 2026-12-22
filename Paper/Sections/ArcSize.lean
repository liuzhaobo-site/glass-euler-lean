import Paper.Sections.AcousticArc
import Paper.Sections.Charts
import Paper.Sections.Reset
import Paper.Sections.Characteristics

/-! Uniform estimates for small acoustic arcs in §2.2. The last parameter
in the joint state and speed maps is the actual strength σ = d y. -/

noncomputable section
open Real Set Metric
open scoped ContDiff
namespace Glass

private abbrev ArcArgs := (ℝ × ℝ × ℝ × ℝ) × ℝ

private def jointState (γ : ℝ) (z : ArcArgs) :=
  gasState γ (simpleQ z.1.1 z.1.2.1 z.2)
    (simpleV γ z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) z.1.2.2.2

private def jointC (γ : ℝ) (z : ArcArgs) :=
  acousticC γ (simpleQ z.1.1 z.1.2.1 z.2) z.1.2.2.2

private theorem arc_joint_smooth (γ : ℝ) :
    ContDiff ℝ ∞ (jointState γ) ∧ ContDiff ℝ ∞ (jointC γ) := by
  constructor
  · let w (z : ArcArgs) := triple
      (gasTau γ (simpleQ z.1.1 z.1.2.1 z.2) z.1.2.2.2)
      (simpleV γ z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2)
      (exp (simpleQ z.1.1 z.1.2.1 z.2))
    change ContDiff ℝ ∞ (conserved γ ∘ w)
    apply (conserved_smooth γ).comp
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun z : ArcArgs => gasTau γ (simpleQ z.1.1 z.1.2.1 z.2) z.1.2.2.2)
      simp only [gasTau,simpleQ,div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ArcArgs =>
        simpleV γ z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2)
      simp only [simpleV,gasH,simpleQ,div_eq_mul_inv]
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ArcArgs => exp (simpleQ z.1.1 z.1.2.1 z.2))
      unfold simpleQ
      fun_prop
  · unfold jointC acousticC cOut simpleQ
    simp only [div_eq_mul_inv]
    fun_prop

theorem arc_size {γ : ℝ} (hg : 1 < γ) (M : ℝ) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧
      ∀ ε q v S d : ℝ, ε^2 = 1 → |q| ≤ M → |v| ≤ M → |S| ≤ M → |d| ≤ 1 →
      (∀ y ∈ Icc (0 : ℝ) 1, m ≤ ε * arcSpeed γ ε q S d y) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        ‖arc γ ε q v S d y - arc γ ε q v S d z‖ ≤ C * |d| * |y-z| ∧
        |arcSpeed γ ε q S d y - arcSpeed γ ε q S d z| ≤ C * |d| * |y-z|) := by
  let R := |M| + 1
  let K := closedBall (0 : ArcArgs) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hconv : Convex ℝ K := convex_closedBall _ _
  obtain ⟨hu,hc⟩ := arc_joint_smooth γ
  obtain ⟨A,hA⟩ := hu.contDiffOn.exists_lipschitzOnWith (by decide) hconv hK
  obtain ⟨B,hB⟩ := hc.contDiffOn.exists_lipschitzOnWith (by decide) hconv hK
  have hcp (z : ArcArgs) : 0 < jointC γ z := acousticC_pos hg _ _
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (hc.continuous.continuousOn.inv₀ (fun z _ => (hcp z).ne'))
  let C := (A : ℝ) + B + 1
  have ha : (A : ℝ) ≤ C :=
    (le_add_of_nonneg_right B.coe_nonneg).trans (le_add_of_nonneg_right zero_le_one)
  have hb : (B : ℝ) ≤ C :=
    (le_add_of_nonneg_left A.coe_nonneg).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨(|D|+1)⁻¹,C,by positivity,by unfold C; positivity,?_⟩
  intro ε q v S d hε hq hv hS hd
  have he : |ε| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs,hε,one_pow])
  let X (y : ℝ) : ArcArgs := ((ε,q,v,S),d*y)
  have hX (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : X y ∈ K := by
    have hM : M ≤ R := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    have hR : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
    have hdy : |d*y| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans hd
    rw [mem_closedBall,dist_zero_right]
    simp only [X,Prod.norm_def,Real.norm_eq_abs,max_le_iff,he]
    exact ⟨⟨hR,hq.trans hM,hv.trans hM,hS.trans hM⟩,hdy.trans hR⟩
  constructor
  · intro y hy
    rw [arcSpeed, ← mul_assoc, ← pow_two, hε, one_mul]
    change (|D|+1)⁻¹ ≤ jointC γ (X y)
    rw [inv_le_comm₀ (by positivity) (hcp _)]
    have h : ‖(jointC γ (X y))⁻¹‖ ≤ D := hD _ (hX y hy)
    rw [Real.norm_of_nonneg (inv_pos.mpr (hcp _)).le] at h
    exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  · intro y hy z hz
    have hn : ‖X y - X z‖ = |d| * |y-z| := by
      simp [X,Prod.norm_def,← mul_sub]
      positivity
    have hl : C * ‖X y - X z‖ = C * |d| * |y-z| := by rw [hn,mul_assoc]
    constructor
    · exact (hA.norm_sub_le (hX y hy) (hX z hz)).trans
        ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq hl)
    · rw [arcSpeed,arcSpeed,← mul_sub,abs_mul,he,one_mul,← Real.norm_eq_abs]
      exact (hB.norm_sub_le (hX y hy) (hX z hz)).trans
        ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq hl)

end Glass
