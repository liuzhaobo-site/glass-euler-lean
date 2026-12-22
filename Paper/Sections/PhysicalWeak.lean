import Paper.Sections.TimeMirror
import Paper.Sections.ReverseLimit

open Set MeasureTheory Metric
namespace Glass
variable {γ L T C ρ : ℝ} {p : State} {U : Path}

/-- The weak formulation of conservation and nonnegative entropy production
in physical time, prior to the general convex entropy criterion. -/
def PhysicalWeak (γ L T : ℝ) (U : Path) : Prop :=
  (∀ i : Fin 3, ∀ φ : Test, IsTest L T φ →
    weak L T U (fun u => u i) (fun u => flux γ u i) φ = 0) ∧
  (∀ φ : Test, IsTest L T φ → (∀ z, 0 ≤ φ z) →
    weak L T U (entropy γ) (fun _ => 0) φ ≤ 0)

theorem weak_mirror_neg (U : Path) (E Q : State → ℝ) {φ : Test} (hφ : IsTest L T φ) :
    weak L T (fun t => U (T-t)) E Q φ =
      -weak L T U E (fun u => -Q u) (φ ∘ mirror T) := by
  rw [weak_mirror U E Q hφ, weak, weak, ←integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [neg_mul, neg_add, neg_neg]

theorem physical_of_reverse (h : ReverseWeak γ L T U) :
    PhysicalWeak γ L T (fun t => U (T-t)) := by
  constructor
  · intro i φ ht
    rw [weak_mirror_neg U _ _ ht, h.1 i _ (mirror_test ht), neg_zero]
  · intro φ ht hp
    rw [weak_mirror_neg U _ _ ht]
    simp only [neg_zero, neg_nonpos]
    exact h.2 _ (mirror_test ht) (fun z => hp _)

theorem reverse_regularity (hb : Budget L T p ρ U) (hl : LipBound L T C U)
    (hm : StripMeasurable L T U) :
    Budget L T p ρ (fun t => U (T-t)) ∧ LipBound L T C (fun t => U (T-t)) ∧
    StripMeasurable L T (fun t => U (T-t)) := by
  have h (t : ℝ) (ht : t ∈ Icc 0 T) : T-t ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hl' : LipBound L T C (fun t => U (T-t)) := by
    intro s hs t ht
    have hi := hl _ (h s hs) _ (h t ht)
    rw [show T-t-(T-s) = -(t-s) by ring, abs_neg] at hi
    exact hi
  refine ⟨⟨lip_continuous (fun t ht => (hb.2 _ (h t ht)).1) hl',
    fun t ht => hb.2 _ (h t ht)⟩, hl', ?_⟩
  exact AEStronglyMeasurable.comp_quasiMeasurePreserving hm
    (mirror_preserving L T).quasiMeasurePreserving

end Glass
