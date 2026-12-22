import Next.SlabSound
import Next.WindowConvergence
import Next.IntervalTracking

open Set MeasureTheory Metric Filter
open scoped Topology
namespace Glass

def RecordedSlice (γ L A V t : ℝ) (p : State) (u : Profile) (b : SlabData) : Prop :=
  Monotone (slabPos b t) ∧ SliceEq L u (slabProfile γ b t) ∧
  slabState γ b 0 = p ∧ b.p b.m = b.p 0 ∧
  (∃ (δ S : ℝ) (K : Set (ℝ × ℝ × ℝ)), ∀ i : Fin b.m,
    (b.f i).OnRow γ δ S K (b.p i.val) (b.p (i.val+1)) (b.s i)) ∧
  (∀ i, (b.f i).Small γ V) ∧
  (∑ i, (|(b.f i).left|+|(b.f i).right|)) ≤ A ∧
  (∑ i, (b.f i).extra) ≤ A*V

def RecordedFlight (L A V : ℝ) (b : SlabData) : Prop :=
  ∃ e : Fin b.m → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ A*V ∧
    (∀ i, e i < |(b.f i).left| → DirectFlight 0 L (slabPos b 4 i) false) ∧
    (∀ i, e i < |(b.f i).right| → DirectFlight 0 L (slabPos b 4 i) true)

theorem recorded_sound {γ L A V t : ℝ} {p : State} {u : Profile} {b : SlabData}
    (hg : 1 < γ) (hL : 0 < L) (h : RecordedSlice γ L A V t p u b) :
    (∑ i, (((b.f i).deltaState γ).2.1 - ((b.f i).deltaState γ).1)) = 0 ∧
    ∀ᵐ y ∂dx 1, acousticSlice γ (slabPos b t) b.f (L*y) =
      p2 γ (u (L*y)) - p2 γ p := by
  obtain ⟨hm,he,hp,ht,⟨_,_,_,hf⟩,_⟩ := h
  obtain ⟨hz,hr⟩ := slab_sound hg hm hf ht
  refine ⟨hz,?_⟩
  have ha : ∀ᵐ y ∂dx 1, u (L*y) = slabProfile γ b t (L*y) := by
    have hx (x : ℝ) : x/L⁻¹ = L*x := by rw [div_inv_eq_mul,mul_comm]
    simpa only [hx,inv_mul_cancel₀ hL.ne'] using
      scale_ae (L := L) (P := fun x => u x = slabProfile γ b t x) (inv_pos.mpr hL) he
  filter_upwards [ha] with y hy
  rw [(hr _).1,hp,hy]

end Glass
