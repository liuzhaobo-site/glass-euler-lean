import Paper.Sections.StationaryAmount

/-! At generation zero (6.1) suffices, with no sharing estimate. -/
noncomputable section
open Real
namespace Glass
theorem initial_output {ι : Type*} [Fintype ι] {W : ι → ℝ}
    {γ h A K H w x y τ c b : ℝ} {φ X Y ma md B m R : ℝ → ℝ}
    (hg : 1 < γ) (hh : 0 < h) (hA : 0 < A) (hc : 0 < c) (hb : 0 < b)
    (hs : c ≤ (amountCoeff γ h A K)^2)
    (hW : ∀ i, 0 ≤ W i) (ht : (∑ i, W i) ≤ c*b^6) (i : ι)
    (hφ : IsLeafKernel φ) (hw : 0 < w) (hx : |x-y| ≤ w)
    (hcross : CellCrossing γ h A (exp (-K)) (scaledTarget W (generationMass c b 0) i)
      b H (w^5) (w^5) w y τ φ X Y ma md B)
    (hm : StationaryBalance K H m R B) :
    W i / w ≤ m H * leafShape φ (2*w) (x-y) := by
  have h := generation_amount (n := 1) (C := 0) (X := X) (Y := Y) (ma := ma) (md := md)
    (τ := τ) hg hh hA hc hb (fun _ => W) (fun _ _ => hW) ht (fun j hj => by omega)
    0 zero_lt_one i hφ (pow_pos hw 5) (pow_pos hw 5) hw hx (by simpa using hcross) hm
  have hq := h.1.trans h.2
  norm_num [shareCoeff] at hq
  exact zero_generation_cover (amountCoeff_pos hg hh hA K) hc hs hw (hW i) hq

end Glass

