import Paper.Sections.GroupCell
import Paper.Sections.GroupCorrection
import Paper.Sections.RunSystem
import Paper.Sections.UniformInverse
import Paper.Sections.Relative

/-! §9.2. Uniform norm estimate for the unprojected cell correction. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


def cellCorrection {L : ℕ} (γ : ℝ) (a : TrialBand (Fin L) .a H) (U : Path)
    (H₀ : ℝ → ℝ) (N : ℕ) (u : Fin (10*N)) (l : Fin L) (t x : ℝ) :=
  (meshCell 0 N u.val).indicator (fun z => a.labelDensity t z l •
    groupCorrection γ a U H₀ (meshWidth 0 N) t l) x

def SharedSpeed {L : ℕ} (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w : ℝ) : Prop :=
  Monotone (fun i => a.X i 0) ∧ L * w^3 ≤ 1/16 ∧
    ∀ l j, ∀ᵐ s ∂volume.restrict (Icc 0 H),
      0 < groupWeight H₀ w (fun i => a.X i 0) s l j → deriv (a.X j) s = deriv (a.X l) s

theorem cell_correction_bound {H₀ : ℝ → ℝ} (hg : 1 < γ) (hH : 0 ≤ H) (hp : IsCutProfile H₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν α : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : TrialRun (Fin L) κ ν α n H} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      IsLeafKernel φ → meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) →
      (∀ l, F.a.φ l = leafShape φ (meshWidth 0 N ^ 5)) →
      SharedSpeed F.a H₀ (meshWidth 0 N) →
      ∀ u : Fin (10*N), ∀ x ∈ meshCell 0 N u.val, ∀ t ∈ Ioo 0 H, ∀ l,
        ‖cellCorrection γ F.a F.U H₀ N u l t x‖ ≤
          C*F.a.labelDensity t x l*bandCost F.a H₀ φ (meshWidth 0 N) (meshCenter N u) t := by
  have hu : IsUnit (stateMatrix γ (reference γ)) := gasMatrix_isUnit _ _ _ _
  obtain ⟨r,M,hr,_,hM,hinv⟩ := uniform_inverse hu
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨β,_,hβ,_,hs⟩ := run_system hg hH
  obtain ⟨η,C,_,hη,hC,_,hc⟩ := cutBound hg (show reference γ 1 = 0 from rfl) hH hp
  have hM' : 0 < M := one_pos.trans_le hM
  refine ⟨min (min β 1) (min (δ/11) (η/11)),M^2*(2*C),by positivity,by positivity,?_⟩
  intro b hb c hcb κ ν α _ _ L N n F φ hv hsign hφ hw hf hgroup u x hx t ht l
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hβ',hb₁⟩ := le_min_iff.mp h₁
  obtain ⟨hδ',hη'⟩ := le_min_iff.mp h₂
  have ht' := Ioo_subset_Icc_self ht
  have hq := F.a.density_pos ht' x l
  rw [cellCorrection,indicator_of_mem hx,norm_smul,Real.norm_of_nonneg hq]
  rcases hq.eq_or_lt with he|hq'
  · rw [← he,mul_zero,zero_mul,zero_mul]
  have hV : 0 ≤ 11*b := mul_nonneg (by norm_num) hb.1.le
  have hsys := (hs b ⟨hb.1,hβ'⟩ c hcb hv hsign).1
  have hZ (z) := (hinv _ (hz (11*b) ⟨hV,by linarith⟩ hsys t ht' z)).2
  have hinit := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hcb.2).2
  norm_num at hinit
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  have hbound := (hc (11*b) ⟨hV,by linarith⟩ hv.motion data hv.eq hinit _ hw.1).1 t ht' l
  have hpos := F.a.group_cell_of_speed (u := u) hx hq' hφ (hf l) hw hp ht'
    hgroup.1 hgroup.2.1 (hgroup.2.2 l)
  have hout := group_correction_bound (U := F.U) (a := F.a) (y := meshCenter N u) ht' hφ hw.1
    hC.le hM'.le (fun z => (hZ z).1) (fun z => (hZ z).2) hbound (fun j => (hpos j).1)
  exact (mul_le_mul_of_nonneg_left hout hq).trans_eq (by ring)

end Glass
