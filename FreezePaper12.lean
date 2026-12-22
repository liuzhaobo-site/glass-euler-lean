import MeshRate12
import Signed12

/-! Literal O_H(ω² V) test-freezing bound in §9.2. The width of an
a-envelope is bounded by counting ALL target and compensator slots. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Classical
namespace Glass.Reverse12.Weighted.RateMap

variable {H t w γ V B δ : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {r : Fin (10*N) ≃ ν} {y : ν → ℝ} {J : Finset (Fin L)}
    {M : Schedule H N S J} {D : Fin L → κ → ℝ}

theorem quadratic_width {a : TrialBand (Fin L) .a H}
    (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w) (hb : L*w^2 ≤ B) (l : Fin L) :
    waveRight a H₀ w t l - waveLeft a H₀ w t l ≤ (B+2)*w^2 := by
  obtain ⟨i,j,hi,hj,_⟩ := wave_edges hc hw.1 a t l
  rw [hi,hj]
  have heq := group_equivalence hc hw.1 (fun k => a.X k 0) t
  have hp := heq.trans (heq.symm i.property) j.property
  have hd := group_diameter (X := fun i => a.X i t) hc hw.1 hs.1 ht.1 hb hp
    (a.group_spacing hc hw.1 ht hp (hs.2.2 i j))
  have he : w^5 ≤ w^2 := pow_le_pow_of_le_one hw.1.le (hw.2.trans (by norm_num)) (by decide)
  linarith only [(abs_le.mp hd).2,he]

def testCost {ι : Type} {j : SpeedBand} (a : TrialBand ι j H)
    (A : Finset ι) (e : ι → ℝ) (ψ : Test) (t : ℝ) :=
  ∑ i ∈ A, ∫ x, a.labelDensity t x i * |ψ (t,x) - ψ (t,e i)|

theorem testCost_le {ι : Type} [Fintype ι] {j : SpeedBand} (a : TrialBand ι j H)
    (A : Finset ι) (e : ι → ℝ) (ψ : Test) (hψ : UnitTest 1 H ψ)
    (ht : t ∈ Icc 0 H) (ha : a.total H ≤ 2*V) (hδ : 0 ≤ δ)
    (hs : ∀ i ∈ A, ∀ x, a.labelDensity t x i ≠ 0 → |x-e i| ≤ δ) :
    testCost a A e ψ t ≤ 2*V*δ := by
  have hx (i) (hi : i ∈ A) (x : ℝ) :
      a.labelDensity t x i * |ψ (t,x) - ψ (t,e i)| ≤ a.labelDensity t x i * δ := by
    by_cases hz : a.labelDensity t x i = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left ((hψ.space_lip t x _).trans (hs i hi x hz))
      (a.density_pos ht x i)
  have hmass : (∑ i ∈ A, a.m i t) ≤ 2*V := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => a.pos i t ht)).trans ?_
    exact (Finset.sum_le_sum fun i _ =>
      (a.running (right_mem_Icc.mpr (ht.1.trans ht.2)) i).2 t ht).trans ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass hδ)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : Continuous (fun x => a.labelDensity t x i * |ψ (t,x) - ψ (t,e i)|) :=
    ((a.label_spec ht i).1.mul
    ((hψ.1.1.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)).sub
      (continuous_const (y := ψ (t,e i)))).abs)
  have hu := (a.label_spec ht i).2.2.mul_const δ
  have hv : Integrable (fun x => a.labelDensity t x i * |ψ (t,x) - ψ (t,e i)|) := hu.mono' h.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (a.density_pos ht x i) (abs_nonneg _))]
    exact hx i hi x)
  refine (integral_mono hv hu (hx i hi)).trans_eq ?_
  rw [integral_mul_const,a.label_mass]

theorem Fixed.freeze (g : Fixed γ V F H₀ φ r S y J M D) (ho : F.Observables γ)
    (hc : IsCutProfile H₀) (ht : t ∈ Icc 0 H)
    (ha : F.a.total H ≤ 2*V) (hd : F.d.total H ≤ 2*V)
    (ψ : Test) (hψ : UnitTest 1 H ψ) :
    let w := meshWidth 0 N
    testCost F.a Finset.univ (waveLeft F.a H₀ w t) ψ t +
      testCost F.d S (fun i => F.d.X i t - w^5) ψ t ≤ (6*(H+2)+8)*w^2*V := by
  intro w
  have hh := ht.1.trans ht.2
  have hw := g.plan.small
  have hw' : 0 < w := hw.1
  have hs := M.shared g.targets.some hh g.mesh g.fine hc g.ordered g.waves
    (g.path.flow hh hw.1 ho g.motion)
  have hL := (M.bounds g.targets.some hh g.mesh g.fine).2.1
  have ha' := testCost_le F.a Finset.univ (waveLeft F.a H₀ w t) ψ hψ ht ha
    (by positivity : 0 ≤ (3*(H+2)+2)*w^2) (by
      intro i _ x hx
      let k : waveGroup F.a H₀ w t i := ⟨i,(group_equivalence hc hw' _ t).refl i⟩
      have h := not_not.mp (mt (wave_support hc hw' g.plan.kernel
        (fun j => (g.plan.left j).2) k (x := x)) hx)
      rw [abs_of_nonneg (sub_nonneg.mpr h.1.le)]
      exact (sub_le_sub h.2 le_rfl).trans (quadratic_width hc hw ht hs hL i))
  have hd' := testCost_le F.d S (fun i => F.d.X i t - w^5) ψ hψ ht hd
    (by positivity : 0 ≤ 2*w^2) (by
      intro i _ x hx
      have h : |x-F.d.X i t| < w^5 := by
        by_contra! hn
        exact hx (by rw [TrialBand.labelDensity,(g.plan.right i).2,
          leafShape_zero g.plan.kernel (pow_pos hw' _) hn,mul_zero])
      have he : w^5 ≤ w^2 := pow_le_pow_of_le_one hw'.le (hw.2.trans (by norm_num)) (by decide)
      rw [abs_le]
      constructor <;> linarith only [abs_lt.mp h,he,show 0 ≤ w^2 by positivity])
  exact (add_le_add ha' hd').trans_eq (by ring)

end Glass.Reverse12.Weighted.RateMap
