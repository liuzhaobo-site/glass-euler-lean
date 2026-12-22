import Paper.Sections.WaveMotion
import Paper.Sections.CutAggregate
import Paper.Sections.SameFamily

/-! §9.3. Sum frozen errors once per positive-weight class. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t C w E : ℝ} {L N n : ℕ} {H₀ : ℝ → ℝ} {κ ν : Type}
  [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem wave_sum_of_groups {a : TrialBand (Fin L) .a H} {R : Fin L → GasMatrix}
    (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hR : ∀ i, R i = shockField γ (-1)
      (blendMass (groupWeight H₀ w (fun l => a.X l 0) t) (fun l => a.m l t) i))
    (f : Fin L → State)
    (hf : ∀ l, ‖∑ i : waveGroup a H₀ w t l, f i‖ ≤
      C * (w * waveMass a H₀ w t l + waveMass a H₀ w t l * E +
        ∑ i : waveGroup a H₀ w t l, a.m i t *
          (‖R i - shockField γ (-1) (waveMass a H₀ w t l)‖ + 4*E))) :
    ‖∑ i, f i‖ ≤ C * (w * a.total t + 5 * a.total t * E +
      cutGapSum γ (groupWeight H₀ w (fun i => a.X i 0)) (fun s i => a.m i s) t) := by
  obtain ⟨T,rep,hpart⟩ := wave_group_partition a t hc hw
  let e := fun i => a.m i t * ‖R i - shockField γ (-1) (waveMass a H₀ w t i)‖
  let g := fun i => C * ((w + 5 * E) * a.m i t + e i)
  have hg (l) : ‖∑ i : waveGroup a H₀ w t l, f i‖ ≤
      ∑ i : waveGroup a H₀ w t l, g i := by
    refine (hf l).trans_eq ?_
    have hmass : waveMass a H₀ w t l = ∑ i : waveGroup a H₀ w t l, a.m i t :=
      group_class_mass _ _ _ _ _ _
    have he (i : waveGroup a H₀ w t l) :
        a.m i t * (‖R i - shockField γ (-1) (waveMass a H₀ w t l)‖ + 4*E) =
          e i + a.m i t * (4*E) := by
      have h : waveMass a H₀ w t l = waveMass a H₀ w t i :=
        group_activeMass hc hw i.property (fun j => a.m j t)
      rw [h,mul_add]
    simp only [he,g,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← hmass]
    ring
  calc
    _ = ‖∑ s : ↥T, ∑ i : waveGroup a H₀ w t (rep s), f i‖ := congrArg Norm.norm (hpart f).symm
    _ ≤ ∑ s : ↥T, ∑ i : waveGroup a H₀ w t (rep s), g i :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => hg (rep s))
    _ = ∑ i, g i := hpart g
    _ = C * ((w + 5 * E) * (∑ i, a.m i t) + ∑ i, e i) := by
      simp only [g,← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ C * ((w + 5 * E) * a.total t + ∑ i, e i) := by
      have h : (∑ i, a.m i t) ≤ a.total t :=
        Finset.sum_le_sum fun i _ => (a.running ht i).2 _ (right_mem_Icc.mpr ht.1)
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w + 5 * E)) le_rfl) hC
    _ = _ := by
      rw [show (w + 5 * E) * a.total t = w * a.total t + 5 * a.total t * E by ring]
      simp only [e,hR,waveMass,cutGapSum]

def waveSumCost (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ) (C t : ℝ) :=
  let w := meshWidth 0 N
  let E := sweptCost F.a F.d w t + sweptCost F.a F.k w t
  C * (w * F.a.total t + 5 * F.a.total t * E +
    cutGapSum γ (groupWeight H₀ w (fun i => F.a.X i 0)) (fun s i => F.a.m i s) t)

theorem wave_sum (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (ht : t ∈ Icc 0 H) (hC : 0 ≤ C) (hr : MeshGenerators γ F H₀ S)
    (f : Fin L → State) :
    let w := meshWidth 0 N
    let E := sweptCost F.a F.d w t + sweptCost F.a F.k w t
    (∀ l, ‖∑ i : waveGroup F.a H₀ w t l, f i‖ ≤
      C * (w * waveMass F.a H₀ w t l + waveMass F.a H₀ w t l * E +
        ∑ i : waveGroup F.a H₀ w t l, F.a.m i t *
          (‖F.R t (la i) - shockField γ (-1) (waveMass F.a H₀ w t l)‖ + 4*E))) →
    ‖∑ i, f i‖ ≤ waveSumCost γ F H₀ C t := by
  intro w E hf
  exact wave_sum_of_groups (a := F.a) (R := fun i => F.R t (la i)) hc hw ht hC
    (add_nonneg (sweptCost_nonneg F.a F.d w ht) (sweptCost_nonneg F.a F.k w ht))
    (hr.left t ht) f hf

end Glass
