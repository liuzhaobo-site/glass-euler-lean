import Paper.Sections.WaveCover
import Paper.Sections.SpeedCorrection

/-! §8.1. Velocity evaluated at the left edge of the moving envelope.
The union is over preceding envelopes, with no repetition in its integral. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

def precedingWaves (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  ⋃ k : Fin L, ⋃ (_ : waveRight a H₀ w t k ≤ waveLeft a H₀ w t l),
    Ioc (waveLeft a H₀ w t k) (waveRight a H₀ w t k)

theorem preceding_measurable (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :
    MeasurableSet (precedingWaves a H₀ w t l) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioc

theorem preceding_cover (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w) (l : Fin L) :
    precedingWaves a H₀ w t l ⊆ ⋃ k, Icc (a.X k t - 2*w^4) (a.X k t + 2*w^4) :=
  iUnion_subset fun k => iUnion_subset fun _ =>
    Ioc_subset_Icc_self.trans (wave_cover hc hw ht hs k)

def waveMass (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  activeMass (groupWeight H₀ w (fun i => a.X i 0) t) (fun i => a.m i t) l

def waveReference (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ) (t : ℝ)
    (l : Fin L) :=
  let u := F.U t (waveLeft F.a H₀ (meshWidth 0 N) t l)
  acousticC γ (log (pressure γ u)) (entropy γ u) *
    chi γ (waveMass F.a H₀ (meshWidth 0 N) t l)

def WaveMotion (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l, ∀ i : waveGroup F.a H₀ (meshWidth 0 N) t l,
    F.v t (la i) = waveReference γ F H₀ t l *
      exp (-speedCorrection γ (bandsQ F.a F.d F.k t) (F.R t)
        (precedingWaves F.a H₀ (meshWidth 0 N) t l))

theorem corrected_reference {u v e E : ℝ} (hv : |v| ≤ 2) (h : v = u * exp (-e))
    (he : |e| ≤ 1) (hE : |e| ≤ E) : |u| ≤ 6 ∧ |v-u| ≤ 4*E := by
  have hu : v * exp e = u := by rw [h,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  have hd : |v-u| ≤ 4*|e| := by
    rw [abs_sub_comm,← hu,← mul_sub_one,abs_mul]
    calc
      _ ≤ 2*(2*|e|) := mul_le_mul hv (abs_exp_sub_one_le he) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  exact ⟨by linarith only [hd,hv,he,abs_sub_abs_le_abs_sub u v,abs_sub_comm u v],
    hd.trans (by linarith only [hE])⟩

end Glass
