import Paper.Sections.SpatialColumn

/-! Bounds for the absolute integrals of mass columns, before conjugation. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


theorem blend_variation {ι : Type} [Fintype ι] {ε K : ℝ}
    {p : ι → ι → ℝ} {m : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hg : 1 < γ) (hK : 0 ≤ K)
    (hd : ∀ y ∈ Icc (0:ℝ) 1, ‖shockField γ ε y‖ ≤ K ∧ ‖deriv (shockField γ ε) y‖ ≤ K*y)
    (hp : ∀ i j, p i j ∈ Icc (0:ℝ) 1) (hm : ∀ i, 0 ≤ m i)
    (ht : ∑ i, m i ≤ 1) (l : ι)
    (hs : ∀ i, Integrable (φ i) ∧ (∀ x, 0 ≤ φ i x) ∧ (∫ x, φ i x) = 1) :
    Integrable (blendColumn γ ε p φ m l) ∧
    (∫ x, ‖blendColumn γ ε p φ m l x‖) ≤ 3*K := by
  obtain ⟨hi,hb⟩ := column_integral_bound hg hK (fun y hy => (hd y hy).2)
    hp hm ht le_rfl l (fun i => (hs i).1) (fun i => (hs i).2.1) (fun i => (hs i).2.2)
  have hj := (hs l).1.smul_const (shockField γ ε 0)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ x, ‖blendColumn γ ε p φ m l x - φ l x • shockField γ ε 0‖ +
        ‖φ l x • shockField γ ε 0‖ := by
      exact integral_mono hi.norm ((hi.sub hj).norm.add hj.norm) fun x => norm_le_norm_sub_add _ _
    _ ≤ _ := by
      have hsub : Integrable (fun x => blendColumn γ ε p φ m l x - φ l x • shockField γ ε 0) :=
        hi.sub hj
      rw [integral_add hsub.norm hj.norm]
      simp_rw [norm_smul,fun x => Real.norm_of_nonneg ((hs l).2.1 x)]
      rw [integral_mul_const,(hs l).2.2]
      linarith [(hd 0 (left_mem_Icc.mpr zero_le_one)).1]

theorem base_variation (hg : 1 < γ) {H₀ : ℝ → ℝ} (hc : IsCutProfile H₀) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ} {H : ℝ}
      (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (t : ℝ), t ∈ Icc 0 H →
      (∑ e, ∫ x, bandsQ F.a F.d F.k t e x) ≤ 1 → ∀ e,
      Integrable (baseDensity γ F H₀ S t e) ∧ (∫ x, ‖baseDensity γ F H₀ S t e x‖) ≤ K := by
  obtain ⟨K,hK,h,hk⟩ := generator_bound hg
  refine ⟨3*K,by positivity,?_⟩
  intro κ ν _ _ L N n H F S t ht hm e
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hm
  simp only [bandsQ,Sum.elim_inl,Sum.elim_inr,TrialBand.label_mass] at hm
  have hp (e) := bandsShape_spec F.a F.d F.k t e
  have ha := Finset.sum_nonneg (s := Finset.univ) (fun i _ => F.a.pos i t ht)
  have hd := Finset.sum_nonneg (s := Finset.univ) (fun i _ => F.d.pos i t ht)
  have hk' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => F.k.pos i t ht)
  have ho (e) (R : GasMatrix) (hr : ‖R‖ ≤ K) :
      Integrable (fun x => bandsShape F.a F.d F.k t e x • R) ∧
      (∫ x, ‖bandsShape F.a F.d F.k t e x • R‖) ≤ 3*K := by
    refine ⟨(hp e).1.smul_const R,?_⟩
    simp_rw [norm_smul,fun x => Real.norm_of_nonneg ((hp e).2.1 x)]
    rw [integral_mul_const,(hp e).2.2]
    linarith
  rcases e with (l|i)|r
  · refine blend_variation hg hK.le (h (-1) (Or.inl rfl))
      (p := groupWeight H₀ (meshWidth 0 N) (fun j => F.a.X j 0) t)
      (φ := fun i => bandsShape F.a F.d F.k t (la i)) ?_ (fun i => F.a.pos i t ht)
      (by linarith) l (fun j => hp (la j))
    intro i j
    unfold groupWeight cutArray
    split
    · exact right_mem_Icc.mpr zero_le_one
    · exact cutWeight_range hc _ _ _
  · simp only [baseDensity,Sum.elim_inl,Sum.elim_inr]
    split
    · refine blend_variation hg hK.le (h 1 (Or.inr rfl))
        (p := fun i j => if i = j then 1 else 0)
        (φ := fun j => bandsShape F.a F.d F.k t (ld j)) ?_ (fun j => F.d.pos j t ht)
        (by linarith) i (fun j => hp (ld j))
      intro u v
      split <;> simp
    · exact ho (ld i) _ (by rw [← (generator_zero hg).2]; exact (h 1 (Or.inr rfl) 0
        (left_mem_Icc.mpr zero_le_one)).1)
  · exact ho (lk r) _ hk

end Glass
