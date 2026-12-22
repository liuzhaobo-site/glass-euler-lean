import Next.WindowNorm
import Paper.Sections.WaitBudget

open Set MeasureTheory Filter
namespace Glass

theorem window_size_congr {L : ℝ} {f g : Profile} (hL : 0 < L)
    (he : SliceEq L f g) (F : State → State) (p : State) :
    initialSize p (fun y => F (f (L*y))) = initialSize p (fun y => F (g (L*y))) := by
  have hx (x : ℝ) : x/L⁻¹ = L*x := by rw [div_inv_eq_mul,mul_comm]
  have hs : ∀ᵐ y ∂dx 1, f (L*y) = g (L*y) := by
    simpa only [hx,inv_mul_cancel₀ hL.ne'] using
      scale_ae (L := L) (P := fun x => f x = g x) (inv_pos.mpr hL) he
  have h : SliceEq 1 (fun y => F (f (L*y))) (fun y => F (g (L*y))) :=
    hs.mono fun _ h => congrArg F h
  have ha : (fun y => F (f (L*y)) - p) =ᵐ[dx 1] (fun y => F (g (L*y)) - p) :=
    hs.mono fun _ h' => congrArg (fun u => F u - p) h'
  unfold initialSize
  rw [tv_slice_eq h,eLpNorm_congr_ae ha]

end Glass
