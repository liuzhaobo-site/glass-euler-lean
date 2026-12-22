import Next.TrialState
import Paper.Sections.LeafShape

/-! §§7.2–7.3. The state stores signed coordinates. Only the mass
read by a leaf is clipped at zero. Stationary centres are fixed data. -/

noncomputable section
open Set
open scoped NNReal Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {H w : ℝ} {M : ℝ≥0} {φ : ℝ → ℝ}
  (u : ℝ → State ι κ ν) (hu : LipschitzOnWith M u (Icc 0 H))

private def stateBand {α : Type} {j : SpeedBand} (tag : α → Labels ι κ ν)
    (X : α → ℝ → ℝ) (hl : ∀ i, LipschitzOnWith M (X i) (Icc 0 H))
    (hs : ∀ i, InSpeedBand H j (X i)) (hφ : IsLeafKernel φ)
    {r : ℝ} (hr : 0 < r) (hp : LipschitzOnWith M u (Icc 0 H)) :
    TrialBand α j H where
  X := X
  m := fun i t => max ((u t).2.1 (tag i)) 0
  φ := fun _ => leafShape φ r
  A := fun _ => M
  lip := hl
  speed := hs
  cont := fun i => continuous_max.comp_continuousOn
    (((balanceCLM (tag i)).continuous.comp_continuousOn hp.continuousOn).prodMk
      (continuousOn_const (c := (0:ℝ))))
  pos := fun _ _ _ => le_max_right _ _
  shape := fun _ => (leafShape_smooth hφ r).continuous
  compact := fun _ => leafShape_compact hφ hr
  nonneg := fun _ => leafShape_nonneg hφ hr
  prob := fun _ => leafShape_integral hφ hr

def aBand (hu : LipschitzOnWith M u (Icc 0 H))
    (ha : ∀ i, InSpeedBand H .a (fun t => (u t).1.1 i))
    (hφ : IsLeafKernel φ) (hw : 0 < w) : TrialBand ι .a H :=
  stateBand u la (fun i t => (u t).1.1 i) (fun i =>
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      have h := hu.dist_le_mul s hs t ht
      rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at h
      exact (dist_le_pi_dist _ _ i).trans h.1.1) ha hφ (pow_pos hw 5) hu

def dBand (hu : LipschitzOnWith M u (Icc 0 H))
    (hd : ∀ i, InSpeedBand H .d (fun t => (u t).1.2 i))
    (hφ : IsLeafKernel φ) (hw : 0 < w) : TrialBand κ .d H :=
  stateBand u ld (fun i t => (u t).1.2 i) (fun i =>
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      have h := hu.dist_le_mul s hs t ht
      rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at h
      exact (dist_le_pi_dist _ _ i).trans h.1.2) hd hφ (pow_pos hw 5) hu

def kBand (hu : LipschitzOnWith M u (Icc 0 H)) (y : ν → ℝ)
    (hφ : IsLeafKernel φ) (hw : 0 < w) : TrialBand ν .k H :=
  stateBand u lk (fun i _ => y i)
    (fun i => ((LipschitzWith.const (y i)).weaken zero_le).lipschitzOnWith)
    (fun i => stationary_speed H (y i)) hφ (mul_pos two_pos hw) hu

variable (ha : ∀ i, InSpeedBand H .a (fun t => (u t).1.1 i))
  (hd : ∀ i, InSpeedBand H .d (fun t => (u t).1.2 i))
  (y : ν → ℝ) (hφ : IsLeafKernel φ) (hw : 0 < w)

@[simp] theorem aBand_X (i : ι) (t : ℝ) :
    (aBand u hu ha hφ hw).X i t = (u t).1.1 i := rfl

@[simp] theorem dBand_X (i : κ) (t : ℝ) :
    (dBand u hu hd hφ hw).X i t = (u t).1.2 i := rfl

@[simp] theorem kBand_X (i : ν) (t : ℝ) :
    (kBand u hu y hφ hw).X i t = y i := rfl

@[simp] theorem aBand_m (i : ι) (t : ℝ) :
    (aBand u hu ha hφ hw).m i t = max ((u t).2.1 (la i)) 0 := rfl

@[simp] theorem dBand_m (i : κ) (t : ℝ) :
    (dBand u hu hd hφ hw).m i t = max ((u t).2.1 (ld i)) 0 := rfl

@[simp] theorem kBand_m (i : ν) (t : ℝ) :
    (kBand u hu y hφ hw).m i t = max ((u t).2.1 (lk i)) 0 := rfl

@[simp] theorem aBand_φ (i : ι) :
    (aBand u hu ha hφ hw).φ i = leafShape φ (w^5) := rfl

@[simp] theorem dBand_φ (i : κ) :
    (dBand u hu hd hφ hw).φ i = leafShape φ (w^5) := rfl

@[simp] theorem kBand_φ (i : ν) :
    (kBand u hu y hφ hw).φ i = leafShape φ (2*w) := rfl

end Glass.LeafTable
