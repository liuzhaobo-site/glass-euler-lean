import Next.DifferenceZero
import Next.PairDifference

open Filter Set
open scoped Topology
namespace Glass.Tilt

theorem diagonal_unique {F : Velocities} {z w : Bool → Plane → ℝ} {K B : Set Plane}
    {A J : ℝ} (ha : 0 ≤ A) (hJ : 0 ≤ J) (hk : IsCompact K)
    (hf : ∀ i x y, dist (F i x) (F i y) ≤ A * dist x y)
    (hz : ∀ p ∈ K, diagonalAt F z p) (hw : ∀ p ∈ K, diagonalAt F w p)
    (hj : ∀ i, ∀ p ∈ K, |fderiv ℝ (w i) p (0,1)| ≤ J)
    (hb : ∀ i, ∀ p ∈ K, p ∈ B → z i p = w i p)
    (hin : ∀ i, ∀ p ∈ K, p ∉ B →
      ∀ᶠ t in 𝓝[<] p.1, (t,p.2 + (F i (pointArgs z i p)).1*(t-p.1)) ∈ K) :
    ∀ i, EqOn (z i) (w i) K := by
  let D := fun i p => z i p - w i p
  let V := fun i p => (F i (pointArgs z i p)).1
  have hc (i) (p) (hp : p ∈ K) : DifferentiableAt ℝ (D i) p :=
    ((hz p hp i).1.differentiableAt one_ne_zero).sub
      ((hw p hp i).1.differentiableAt one_ne_zero)
  have he := difference_zero (D := D) (V := V) (L := A*(1+J)) hk hc
    (fun i p hp h => sub_eq_zero.mpr (hb i p hp h)) hin
    (fun i p hp _ => pair_difference (hz p hp) (hw p hp) ha hJ (hf i) (hj i p hp))
  exact fun i p hp => sub_eq_zero.mp (he i p hp)

end Glass.Tilt

