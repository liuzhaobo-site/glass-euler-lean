import Next.SliceEntropy
import Next.AuxiliaryProjection

open Set MeasureTheory
namespace Glass

noncomputable def entropyTail {ι : Type*} [Fintype ι] (γ : ℝ) (x : ι → ℝ)
    (f : ι → SliceFront) := leftTailSum x (fun i => ((f i).deltaState γ).2.2)

/-- On a slab between successive interactions, the spatial entropy change
is the projected physical shock weight plus the signed auxiliary projection. -/
theorem entropy_slab {ι : Type*} [Fintype ι] (γ : ℝ) (x y : ι → ℝ)
    (f : ι → SliceFront) (hm : ∀ i, (f i).Moves (x i) (y i)) :
    ∀ᵐ z ∂(volume : Measure ℝ),
      entropyTail γ y f z - entropyTail γ x f z =
      (∑ i, (Ico (min (x i) (y i)) (max (x i) (y i))).indicator
        (fun _ => jump γ (f i).shockMass) z) +
      auxiliaryGain (fun i => (f i).errorS) x y z := by
  have h (i : ι) :
      (Ico (x i) (y i)).indicator (fun _ => (f i).errorS) =ᵐ[volume]
        (Ioc (x i) (y i)).indicator (fun _ => (f i).errorS) :=
    indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc
  have he : ∀ᵐ z ∂(volume : Measure ℝ), ∀ i,
      (Ico (x i) (y i)).indicator (fun _ => (f i).errorS) z =
        (Ioc (x i) (y i)).indicator (fun _ => (f i).errorS) z :=
    ae_all_iff.mpr h
  filter_upwards [he] with z hz
  unfold entropyTail leftTailSum auxiliaryGain
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hz i]
  exact (f i).entropy_move γ (hm i) z

end Glass

