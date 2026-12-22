import Paper.Sections.ReverseEstimates

/-! §6.2. Forward approximations can have a nonzero conservation defect
and negative entropy production before passage to the limit. Reflect
their weak tests to use the compactness theorem for reverse residuals. -/
open Set Filter Metric
open scoped Topology
namespace Glass

theorem forward_limit {γ T ρ C : ℝ} {p : State} {V : ℕ → Path} {a : ℕ → ℝ}
    (hg : 1 < γ) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : ∀ n, Budget 1 T p ρ (V n)) (ha : Tendsto a atTop (𝓝 0))
    (hc : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      l1 1 (V n t) (V n s) ≤ C*|t-s| + a n)
    (hv : ∀ n, StripMeasurable 1 T (V n))
    (hw : ∀ i : Fin 3, ∀ φ : Test, IsTest 1 T φ →
      Tendsto (fun n => weak 1 T (V n) (fun u => u i) (fun u => flux γ u i) φ)
        atTop (𝓝 0))
    (he : ∀ φ : Test, IsTest 1 T φ → (∀ z, 0 ≤ φ z) →
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, weak 1 T (V n) (entropy γ) (fun _ => 0) φ ≤ e n) :
    ∃ (W : Path) (k : ℕ → ℕ), StrictMono k ∧ Budget 1 T p ρ W ∧
      Admissible γ 1 T W ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 1 (V (k n) t) (W t) < ε := by
  let R : ℕ → Path := fun n t => V n (T-t)
  have hrev (t : ℝ) (ht : t ∈ Icc 0 T) : T-t ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hB (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : Near 1 p ρ (R n t) :=
    (hb n).2 _ (hrev t ht)
  have hC (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      l1 1 (R n t) (R n s) ≤ C*|t-s| + a n := by
    have h := hc n _ (hrev s hs) _ (hrev t ht)
    rw [show T-t-(T-s) = -(t-s) by ring,abs_neg] at h
    exact h
  have hV (n : ℕ) : StripMeasurable 1 T (R n) :=
    MeasureTheory.AEStronglyMeasurable.comp_quasiMeasurePreserving (hv n)
      (mirror_preserving 1 T).quasiMeasurePreserving
  have hW (i : Fin 3) (φ : Test) (hφ : IsTest 1 T φ) :
      Tendsto (fun n => weak 1 T (R n) (fun u => u i) (fun u => -(flux γ u i)) φ)
        atTop (𝓝 0) := by
    simp only [R,weak_mirror_neg _ _ _ hφ,neg_neg]
    simpa only [neg_zero] using (hw i _ (mirror_test hφ)).neg
  have hE (φ : Test) (hφ : IsTest 1 T φ) (hn : ∀ z, 0 ≤ φ z) :
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, e n ≤ weak 1 T (R n) (entropy γ) (fun _ => 0) φ := by
    obtain ⟨e,h₁,h₂⟩ := he _ (mirror_test hφ) (fun z => hn _)
    refine ⟨fun n => -e n,by simpa only [neg_zero] using h₁.neg,fun n => ?_⟩
    simpa only [R,weak_mirror_neg _ _ _ hφ,neg_zero,neg_le_neg_iff] using h₂ n
  obtain ⟨W,k,hk',hb',hl,hm,hw',ht⟩ :=
    trial_limit hg one_pos hr hk (V := R) hB ha hC hV hW hE
  obtain ⟨hf,_,hm'⟩ := reverse_regularity hb' hl hm
  refine ⟨fun t => W (T-t),k,hk',hf,
    admissible_of_physical_weak hg one_pos hT hr hk hf hm' (physical_of_reverse hw'),?_⟩
  intro ε hε
  filter_upwards [ht ε hε] with n hh t ht'
  simpa only [R,sub_sub_cancel] using hh _ (hrev t ht')

end Glass
