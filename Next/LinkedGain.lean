import Next.LinkDirection
import Next.LinkBirths
import Next.LinkMatch
import Next.RecordedGain

open Set MeasureTheory
namespace Glass

theorem linked_gain {γ L R T W B : ℝ} {f g : Profile} {P : EntropyRows}
    {next : P.Edge → Option P.Edge} (h : P.Linked next)
    (hp : P.Valid γ T W B)
    (hb : P.linkBirths next false + P.linkBirths next true ≤ R)
    (he : ∀ᵐ y ∂dx 1, P.changeS y = entropy γ (g (L*y)) - entropy γ (f (L*y))) :
    RecordedGain γ L R T W B f g := by
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    P.linkGraph next h false,P.linkGraph next h true,P,?_,?_,?_,hp,P.link_match next h,he⟩
  · simpa only [Bool.false_eq_true,ite_false] using P.link_direction next h hp false
  · simpa only [ite_true] using P.link_direction next h hp true
  · rw [P.link_births next h false,P.link_births next h true]
    exact hb

end Glass
