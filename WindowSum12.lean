import SpatialCells12

/-! Pass from finitely many one-jump lower bounds to the integral over
their disjoint union. Closed endpoints are removed only under volume. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12
variable {L h ρ : ℝ} {f : Profile} {s : Finset ℝ}

theorem windows_measurable (s : Finset ℝ) (h : ℝ) : MeasurableSet (windows s h) :=
  MeasurableSet.biUnion s.countable_toSet (fun _ _ => measurableSet_Icc)

theorem windows_lower (hs : ∀ x ∈ s, x ∈ Ioo 0 L) (F : ℝ → ℝ → ℝ)
    (point : ∀ x ∈ s, ∀ δ : ℝ, 0 < δ → ∀ᶠ h : ℝ in 𝓝[>] 0,
      -δ ≤ ∫ y in Ioo (x-h) x, F h y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Integrable (F h) (dx (L-h)) →
      windows s h ⊆ Ioo 0 (L-h) ∧ -ε ≤ ∫ y in windows s h, F h y := by
  let δ := ε / (s.card+1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hpoint : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ s, -δ ≤ ∫ y in Ioo (x-h) x, F h y :=
    (eventually_all_finset s).mpr (fun x hx => point x hx δ hd)
  have hsub : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ s, Icc (x-h) x ⊆ Ioo 0 (L-h) := by
    refine (eventually_all_finset s).mpr fun x hx => ?_
    have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, h < x :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hs x hx).1)
    have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, h < L-x :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (hs x hx).2))
    filter_upwards [ha,hb] with h ha hb
    exact fun y hy => ⟨(sub_pos.mpr ha).trans_le hy.1,hy.2.trans_lt (by linarith)⟩
  have hdis : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ s, ∀ z ∈ s, x ≠ z →
      Disjoint (Icc (x-h) x) (Icc (z-h) z) := by
    refine (eventually_all_finset s).mpr fun x _ =>
      (eventually_all_finset s).mpr fun z _ => ?_
    by_cases hn : x = z
    · exact Eventually.of_forall fun _ h => (h hn).elim
    have ha : ∀ᶠ h : ℝ in 𝓝[>] 0, h < |x-z| :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hn)))
    filter_upwards [ha] with h hh
    intro _
    refine Set.disjoint_left.mpr (fun y hy hy' => ?_)
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hh
      linarith [hy.2,hy'.1]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hh
      linarith [hy.1,hy'.2]
  filter_upwards [hpoint,hsub,hdis] with h hp hi hdis
  intro hfi
  have hfi' : IntegrableOn (F h) (Ioo 0 (L-h)) := hfi
  refine ⟨iUnion₂_subset hi,?_⟩
  unfold windows
  rw [integral_biUnion_finset s (s := fun x => Icc (x-h) x)
    (fun _ _ => measurableSet_Icc) (fun x hx z hz hn => hdis x hx z hz hn)
    (fun x hx => hfi'.mono_set (hi x hx))]
  calc
    -ε ≤ ∑ _x ∈ s, -δ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have H : δ * (s.card+1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
      linarith
    _ ≤ _ := Finset.sum_le_sum (fun x hx => by
      rw [integral_Icc_eq_integral_Ioo]
      exact hp x hx)

end Glass.JumpSign12
