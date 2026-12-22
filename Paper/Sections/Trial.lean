import Paper.Sections.Speed
import Paper.Sections.Bootstrap

/-! §8.2. Closing the provisional bound for finite families of signed balances.
The estimate for total allocated variation still has to be supplied by (7.6). -/
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Glass

structure TrialBand (ι : Type) (i : SpeedBand) (H : ℝ) where
  X : ι → ℝ → ℝ
  m : ι → ℝ → ℝ
  φ : ι → ℝ → ℝ
  A : ι → ℝ≥0
  lip : ∀ l, LipschitzOnWith (A l) (X l) (Icc 0 H)
  speed : ∀ l, InSpeedBand H i (X l)
  cont : ∀ l, ContinuousOn (m l) (Icc 0 H)
  pos : ∀ l, ∀ t ∈ Icc 0 H, 0 ≤ m l t
  shape : ∀ l, Continuous (φ l)
  compact : ∀ l, HasCompactSupport (φ l)
  nonneg : ∀ l x, 0 ≤ φ l x
  prob : ∀ l, (∫ x, φ l x) = 1

namespace TrialBand
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {i j : SpeedBand} {H t V : ℝ} (F : TrialBand ι i H) (G : TrialBand κ j H)

def total (t : ℝ) := ∑ l, runningMass (F.m l) t

def cross (t : ℝ) := ∫ s in Icc 0 t, ∫ x,
  bandDensity F.X F.m F.φ s x * bandDensity G.X G.m G.φ s x

theorem continuous_total : ContinuousOn F.total (Icc 0 H) :=
  continuousOn_finsetSum _ fun l _ => runningMass_continuous (F.cont l)

omit [Fintype ι] in
theorem running (ht : t ∈ Icc 0 H) (l : ι) :
    0 ≤ runningMass (F.m l) t ∧ ∀ s ∈ Icc 0 t, F.m l s ≤ runningMass (F.m l) t := by
  obtain ⟨s,hs,he,hmax⟩ := runningMass_attains (F.cont l) ht
  rw [he]
  exact ⟨F.pos l s (Icc_subset_Icc_right ht.2 hs),hmax⟩

theorem nonneg_total (ht : t ∈ Icc 0 H) : 0 ≤ F.total t :=
  Finset.sum_nonneg fun l _ => (F.running ht l).1

omit [Fintype ι] in
theorem speed_before (ht : t ∈ Icc 0 H) (l : ι) : InSpeedBand t i (F.X l) :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) (F.speed l)

theorem cross_bound (hne : i ≠ j) (ht : t ∈ Icc 0 H)
    (hf : F.total t ≤ 2*V) (hg : G.total t ≤ 2*V) : F.cross G t ≤ 8*V^2 := by
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  exact interaction_from_bands (M := fun l => runningMass (F.m l) t)
    (P := fun l => runningMass (G.m l) t) hne ht.1
    (fun l => (F.lip l).mono hsub) (fun l => (G.lip l).mono hsub)
    (F.speed_before ht) (G.speed_before ht)
    (fun l => (F.cont l).mono hsub) (fun l => (G.cont l).mono hsub)
    (fun l => (F.running ht l).1) (fun l => (G.running ht l).1)
    (fun l => (F.running ht l).2)
    (fun l s hs => ⟨G.pos l s (hsub hs),(G.running ht l).2 s hs⟩)
    F.shape F.compact F.nonneg F.prob G.shape G.nonneg G.prob hf hg

/-- A signed rate is integrated before truncation at zero. -/
def Balances (r : ι → ℝ → ℝ) : Prop :=
  (∀ l, IntegrableOn (r l) (Icc 0 H)) ∧
  ∀ l, ∀ s ∈ Icc 0 H, F.m l s = max (F.m l 0 + ∫ y in Icc 0 s, r l y) 0

theorem balance_total {r : ι → ℝ → ℝ} (hr : F.Balances r) (ht : t ∈ Icc 0 H) :
    F.total t ≤ F.total 0 + ∑ l, ∫ y in Icc 0 t, |r l y| := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨s,hs,he,_⟩ := runningMass_attains (F.cont l) ht
  rw [he,hr.2 l s (Icc_subset_Icc_right ht.2 hs)]
  have h₀ := F.pos l 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  have he₀ : runningMass (F.m l) 0 = F.m l 0 := by simp [runningMass]
  rw [he₀]
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hi := (hr.1 l).mono_set (Icc_subset_Icc_right ht.2)
  apply max_le
  · apply add_le_add_right
    have ha := integral_mono (hi.mono_set hsub) (hi.mono_set hsub).abs
      (fun x => le_abs_self (r l x))
    exact ha.trans (setIntegral_mono_set hi.abs (Filter.Eventually.of_forall
      fun x => abs_nonneg _) (Filter.Eventually.of_forall fun _ hx => hsub hx))
  · exact add_nonneg h₀ (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)

def spent (r : ι → ℝ → ℝ) (t : ℝ) := ∑ l, ∫ y in Icc 0 t, |r l y|

/-- Summing absolute allocations from the three types of crossings is
an input. The provisional mass bound is discharged by continuity. -/
theorem trial_mass {ν : Type} [Fintype ν] {C : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    {ra : ι → ℝ → ℝ} {rd : κ → ℝ → ℝ} {rk : ν → ℝ → ℝ}
    (ha : a.Balances ra) (hd : d.Balances rd) (hk : k.Balances rk)
    (hV : 0 < V) (hC : 0 ≤ C) (hsmall : 24*C*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V)
    (cost : ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ 2*V →
      spent ra t + spent rd t + spent rk t ≤
        C * (a.cross d t + a.cross k t + k.cross d t)) :
    ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ V + 24*C*V^2 := by
  apply mass_bootstrap hV (by positivity : 0 ≤ 24*C) hsmall
    ((a.continuous_total.add d.continuous_total).add k.continuous_total) h₀
  intro t ht htmp
  have h1 := a.nonneg_total ht
  have h2 := d.nonneg_total ht
  have h3 := k.nonneg_total ht
  change a.total t + d.total t + k.total t ≤ 2*V at htmp
  have hA : a.total t ≤ 2*V := by linarith
  have hD : d.total t ≤ 2*V := by linarith
  have hK : k.total t ≤ 2*V := by linarith
  have hi := (cost t ht htmp).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (a.cross_bound d (fun h => by cases h) ht hA hD)
      (a.cross_bound k (fun h => by cases h) ht hA hK)) (k.cross_bound d (fun h => by cases h) ht hK hD)) hC)
  have h₁ := a.balance_total ha ht
  have h₂ := d.balance_total hd ht
  have h₃ := k.balance_total hk ht
  unfold spent at hi
  change a.total t + d.total t + k.total t ≤ V + 24*C*V^2
  linarith only [h₀, h₁, h₂, h₃, hi]

end TrialBand

end Glass

