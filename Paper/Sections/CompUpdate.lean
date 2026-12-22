import Paper.Sections.BookCompensator

/-! §8.5. Mass of the proposed compensation and continuity from endpoint data.
No continuity hypothesis on the gain and debit integrals separately is needed. -/
noncomputable section
open Set MeasureTheory
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H h B : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

def compUpdate (P : ℝ → ℝ → CrossingBook ι κ ν) (H : ℝ) (l : ι) :=
  max (runningDebit P H l H - runningGain P l H) 0

omit [Fintype ι] in
theorem compUpdate_nonneg (P : ℝ → ℝ → CrossingBook ι κ ν) (H : ℝ) (l : ι) :
    0 ≤ compUpdate P H l := le_max_right _ _

theorem BookTrial.comp_le (ht : BookTrial a d k P h B) (hH : 0 ≤ H) (l : ι) :
    compUpdate P H l ≤ ∫ t in Icc 0 H, |debit P H l t| := by
  have hg : 0 ≤ runningGain P l H := by
    rw [runningGain,intervalIntegral.integral_of_le hH,← integral_Icc_eq_integral_Ioc]
    exact integral_nonneg_of_ae (ht.earned_nonneg l)
  apply max_le _ (integral_nonneg fun _ => abs_nonneg _)
  refine (sub_le_self _ hg).trans ?_
  rw [runningDebit,intervalIntegral.integral_of_le hH,← integral_Icc_eq_integral_Ioc]
  exact integral_mono (ht.debit_integrable l) (ht.debit_integrable l).abs
    (fun _ => le_abs_self _)

theorem BookTrial.comp_sum (ht : BookTrial a d k P h B) (hH : 0 ≤ H) (J : Finset ι) :
    ∑ l ∈ J, compUpdate P H l ≤ ∑ l, ∫ t in Icc 0 H, |debit P H l t| := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg J.subset_univ
    (fun l _ _ => compUpdate_nonneg P H l)).trans ?_
  exact Finset.sum_le_sum fun l _ => ht.comp_le hH l

theorem BookTrial.comp_eq (ht : BookTrial a d k P h B) (hH : 0 ≤ H) (l : ι) :
    compUpdate P H l = max (a.m l 0 - a.signedMass (spaceRate P ∘ la) l H) 0 := by
  rw [compUpdate,ht.signed_account l (right_mem_Icc.mpr hH)]
  congr 1
  ring

section Parameters
variable {X : Type*} [TopologicalSpace X] {s : Set X}
    {A : X → TrialBand ι .a H} {D : X → TrialBand κ .d H} {K : X → TrialBand ν .k H}
    {Q : X → ℝ → ℝ → CrossingBook ι κ ν}

theorem compUpdate_continuousOn (hH : 0 ≤ H)
    (ht : ∀ x ∈ s, BookTrial (A x) (D x) (K x) (Q x) h B) (l : ι)
    (hi : ContinuousOn (fun x => (A x).m l 0) s)
    (hf : ContinuousOn (fun x => (A x).signedMass (spaceRate (Q x) ∘ la) l H) s) :
    ContinuousOn (fun x => compUpdate (Q x) H l) s := by
  have he : ContinuousOn (fun x => max ((A x).m l 0 -
      (A x).signedMass (spaceRate (Q x) ∘ la) l H) 0) s :=
    continuous_max.comp_continuousOn ((hi.sub hf).prodMk continuousOn_const)
  exact he.congr fun x hx => (ht x hx).comp_eq hH l

theorem compUpdate_continuous (hH : 0 ≤ H)
    (ht : ∀ x, BookTrial (A x) (D x) (K x) (Q x) h B) (l : ι)
    (hi : Continuous (fun x => (A x).m l 0))
    (hf : Continuous (fun x => (A x).signedMass (spaceRate (Q x) ∘ la) l H)) :
    Continuous (fun x => compUpdate (Q x) H l) :=
  continuousOn_univ.mp (compUpdate_continuousOn hH (fun x _ => ht x) l
    hi.continuousOn hf.continuousOn)

theorem compUpdate_vector_continuousOn (hH : 0 ≤ H)
    (ht : ∀ x ∈ s, BookTrial (A x) (D x) (K x) (Q x) h B)
    (hi : ∀ l, ContinuousOn (fun x => (A x).m l 0) s)
    (hf : ∀ l, ContinuousOn (fun x => (A x).signedMass (spaceRate (Q x) ∘ la) l H) s) :
    ContinuousOn (fun x => compUpdate (Q x) H) s :=
  continuousOn_pi.mpr fun l => compUpdate_continuousOn hH ht l (hi l) (hf l)

end Parameters
end Glass
