import Paper.Sections.UnitWeak
import Paper.Sections.Leg

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology NNReal
namespace Glass

def reference (γ : ℝ) := conserved γ (triple γ 0 1)

def Stop (γ L : ℝ) (p : State) (c C b₀ : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j * b^2 ≤ c →
    ∀ f : Profile, Near L p (c*j*b^3) f →
    ∃ T : ℝ, 0 < T ∧ T ≤ C*j*L ∧ ∃ q : State, Physical γ q ∧
    ∃ U : Path, Admissible γ L T U ∧ Budget L T p (C*b) U ∧
      SliceEq L (U 0) f ∧ SliceEq L (U T) (const q) ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, |entropy γ (U t x) - entropy γ p| ≤ C*j*b^3

def UnitTermination : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < b₀ ∧ Stop γ 1 (reference γ) c C b₀

variable {γ L T a b z C r : ℝ} {U : Path} {p : State}

theorem lip_near {F : State → State} {f : Profile} (hc : 0 < C)
    (hl : ∀ u v, dist (F u) (F v) ≤ C * dist u v) (hr : 0 < r)
    (hf : Near L p r f) : Near L (F p) (C*r) (F ∘ f) :=
  near_map (C := ⟨C,hc.le⟩) hr hf (LipschitzWith.of_dist_le_mul hl).lipschitzOnWith

theorem unit_budget (ha : 0 < a) (hb : 0 < b) (hc : 0 < C)
    (hl : ∀ u v, dist (unitMap a b z u) (unitMap a b z v) ≤ C * dist u v)
    (hr : 0 < r) (hu : Budget L T p r U) :
    Budget L (unitTime a b*T) (unitMap a b z p) (C*r) (unitPath a b z U) := by
  let D := unitTime a b
  have hd : 0 < D := sqrt_pos.2 (div_pos ha hb)
  have hm : MapsTo (fun t => t/D) (Icc 0 (D*T)) (Icc 0 T) :=
    fun _ h => ⟨div_nonneg h.1 hd.le,(div_le_iff₀ hd).mpr (by rw [mul_comm]; exact h.2)⟩
  have hn (t : ℝ) (ht : t ∈ Icc 0 (D*T)) := lip_near hc hl hr (hu.2 _ (hm ht))
  refine ⟨fun t ht => ⟨(hn t ht).1,?_⟩,hn⟩
  have h' : ContinuousWithinAt (fun s => s/D) (Icc 0 (D*T)) t :=
    (continuous_id.div_const D).continuousWithinAt
  have hz := ((hu.1 _ (hm ht)).2.comp (h'.tendsto_nhdsWithin hm)).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun s => l1_nonneg _ _ _)
    (g := fun s => C * l1 L (U (s/D)) (U (t/D))) _ (by simpa using hz)
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold l1
  rw [← integral_const_mul]
  apply integral_mono ((hn s hs).1.sub (hn t ht).1).norm
    ((((hu.2 _ (hm hs)).1.sub (hu.2 _ (hm ht)).1).norm).const_mul _)
  intro x
  have h := hl (U (s/D) x) (U (t/D) x)
  rw [dist_eq_norm,dist_eq_norm] at h
  exact h

theorem unit_right_inverse (ha : 0 < a) (hb : 0 < b) (z : ℝ) (u : State) :
    unitMap a b z (unitMap a⁻¹ b⁻¹ (-z/√(a*b)) u) = u := by
  have h := unit_inverse (inv_pos.mpr ha) (inv_pos.mpr hb) (-z/√(a*b)) u
  rw [inv_inv,inv_inv,← mul_inv,Real.sqrt_inv,div_inv_eq_mul, neg_div,neg_neg,
    div_mul_cancel₀ _ (sqrt_pos.mpr (mul_pos ha hb)).ne'] at h
  rwa [neg_div]

theorem normalized_eq (hg : 1 < γ) (hp : Physical γ p) :
    normalized γ p p = reference γ := by
  have hg' := one_pos.trans hg
  have hn := (unit_physical (div_pos hg' hp.1) (inv_pos.mpr hp.2) γ (unitShift γ p) p).mpr hp
  exact (conserved_primitive hg hn).symm.trans
    (congrArg (conserved γ) (unit_normalize hg hp).1)

end Glass
