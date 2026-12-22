import Paper.Sections.WaveMotion

/-! §9.3. Actual mass, support and normalization of the moving class. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem wave_mass_le (ht : t ∈ Icc 0 H) (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ)
    (w : ℝ) (l : Fin L) : waveMass a H₀ w t l ∈ Icc (0:ℝ) (a.total t) := by
  constructor
  · unfold waveMass activeMass
    exact Finset.sum_nonneg fun i _ => by split <;> [exact a.pos i t ht;exact le_rfl]
  · unfold waveMass activeMass
    refine le_trans (Finset.sum_le_sum ?_) (a.label_total ht)
    intro i _
    rw [a.label_mass]
    split <;> [exact le_rfl;exact a.pos i t ht]

theorem wave_support (hc : IsCutProfile H₀) (hw : 0 < w)
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (w^5))
    {l : Fin L} (k : waveGroup a H₀ w t l) {x : ℝ}
    (hx : x ∉ Ioc (waveLeft a H₀ w t l) (waveRight a H₀ w t l)) :
    a.labelDensity t x k = 0 := by
  obtain ⟨i,j,hi,hj,h⟩ := wave_edges hc hw a t l
  rw [hi,hj] at hx
  have hd : w^5 ≤ |x-a.X k t| := by
    by_contra! hd
    exact hx (by constructor <;> linarith only [abs_lt.mp hd,(h k).1,(h k).2])
  rw [TrialBand.labelDensity,hf,leafShape_zero hφ (pow_pos hw _) hd,mul_zero]

theorem wave_density (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w)
    (hφ : IsLeafKernel φ) (hf : ∀ i, a.φ i = leafShape φ (w^5)) (l : Fin L) :
    let A := waveLeft a H₀ w t l
    let B := waveRight a H₀ w t l
    (∀ i : waveGroup a H₀ w t l, (∫ x in A..B, a.labelDensity t x i) = a.m i t) ∧
    (∫ x in A..B, ∑ i : waveGroup a H₀ w t l, a.labelDensity t x i) =
      waveMass a H₀ w t l := by
  intro A B
  have hab : A ≤ B := sub_nonneg.mp (wave_width hc hw ht hs l).1
  have h (i : waveGroup a H₀ w t l) : (∫ x in A..B, a.labelDensity t x i) = a.m i t := by
    rw [intervalIntegral.integral_of_le hab,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => wave_support hc hw.1 hφ hf i hx),
      a.label_mass]
  refine ⟨h,?_⟩
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (a.label_spec ht i.val).2.2.intervalIntegrable),waveMass,group_class_mass]
  exact Finset.sum_congr rfl fun i _ => h i

end Glass
