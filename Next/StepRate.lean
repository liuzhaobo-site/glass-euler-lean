import Next.StepExit
import Paper.Sections.BandBalanceODE

/-! §§7.6,8.4. The unique active batch gives a single a.e. derivative on
every prefix, including on a last partial step. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H t s : ℝ} {N : ℕ} {p : P} {u : ℝ → E}
  {f : LaunchBatch H N → P → E → ℝ → E → E}

def actualRate (hw : 0 < meshWidth 0 N)
    (f : LaunchBatch H N → P → E → ℝ → E → E) (p : P) (u : ℝ → E) (s : ℝ) : E :=
  if hs : s ∈ Ico 0 H then
    let j := (launchTime_step hw hs).choose
    f j p (u (launchTime j)) s (u s)
  else 0

theorem actualRate_eq (hw : 0 < meshWidth 0 N) {j : LaunchBatch H N}
    (h : s ∈ Ico (launchTime j) (launchEnd j)) :
    actualRate hw f p u s = f j p (u (launchTime j)) s (u s) := by
  have hs : s ∈ Ico 0 H :=
    ⟨(launchTime_mem hw j).1.trans h.1,h.2.trans_le (launchEnd_spec hw j).2.2⟩
  have hj := h.2
  rw [(launchEnd_spec hw j).1] at hj
  have he := (launchTime_unique hw hs).unique (launchTime_step hw hs).choose_spec
    (show s ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N) from
      ⟨h.1,(lt_min_iff.mp hj).2⟩)
  simp only [actualRate,dif_pos hs,he]

theorem prefixSteps_iff (hw : 0 < meshWidth 0 N) (ht : t ≤ H) :
    PrefixSteps f p u t ↔
    ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt u (actualRate hw f p u s) s := by
  constructor
  · intro h
    rw [← restrict_Ioo_eq_restrict_Icc]
    have ha := ae_all_iff.mpr fun j => (ae_restrict_iff' measurableSet_Icc).mp (h j)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha] with s hs h'
    have hs' : s ∈ Ico 0 H := ⟨hs.1.le,hs.2.trans_le ht⟩
    obtain ⟨j,hj⟩ := launchTime_step hw hs'
    have he : s < launchEnd j := by
      rw [(launchEnd_spec hw j).1]
      exact lt_min hs'.2 hj.2
    rw [actualRate_eq hw (j := j) ⟨hj.1,he⟩]
    exact h' j ⟨hj.1,le_min hs.2.le he.le⟩
  · intro h j
    have h' := ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc (launchTime_mem hw j).1 (min_le_left t (launchEnd j))) h
    rw [← restrict_Ioo_eq_restrict_Icc] at h' ⊢
    filter_upwards [ae_restrict_mem measurableSet_Ioo,h'] with s hs hd
    rw [actualRate_eq hw (j := j) ⟨hs.1.le,(lt_min_iff.mp hs.2).2⟩] at hd
    exact hd

theorem PrefixSteps.project (h : PrefixSteps f p u t) (hw : 0 < meshWidth 0 N)
    (ht : t ∈ Icc 0 H) (hu : AbsolutelyContinuousOnInterval u 0 t)
    (B : E →L[ℝ] ℝ) :
    IntegrableOn (B ∘ actualRate hw f p u) (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, B (u s) = B (u 0) + ∫ r in Icc 0 s, B (actualRate hw f p u r) :=
  TrialBand.ode_projection ht.1 B hu ((prefixSteps_iff hw ht.2).mp h)
    (r := B ∘ actualRate hw f p u) (Eventually.of_forall fun _ => rfl)

end Glass
