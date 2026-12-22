import SignedJacobian12
import Next.FanInverse
open Filter Set Metric
open scoped Topology
namespace Glass.Interaction12

theorem signed_fan_inverse {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ K, ∀ s y : ℝ × ℝ × ℝ,
      ‖s‖ ≤ δ → ‖y-p‖ ≤ δ →
      ∃ a : ℝ × ℝ × ℝ, signedFan γ p a = y ∧ ‖a-s‖ ≤ C * ‖y - signedFan γ p s‖ := by
  let S := (fun p : ℝ × ℝ × ℝ => (p,(0:ℝ × ℝ × ℝ),p)) '' K
  have hs : IsCompact S := hK.image (by fun_prop)
  let T (C : ℝ) := {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
    0 < C ∧ ∃ a, signedFan γ z.1 a = z.2.2 ∧
      ‖a-z.2.1‖ ≤ C * ‖z.2.2 - signedFan γ z.1 z.2.1‖}
  have hcov : S ⊆ ⋃ C : ℝ, interior (T C) := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨C,hC,h⟩ := inverse_error (F := signedFan γ) p
      ((signedFan_reg hg).of_le (by decide)) (signedFan_injective hg p)
    have hz : signedFan γ p 0 = p := by simp [signedFan,signedWave_zero]
    rw [hz] at h
    apply mem_iUnion.mpr
    exact ⟨C,mem_interior_iff_mem_nhds.mpr (h.mono (fun _ he => ⟨hC,he⟩))⟩
  have hm : Monotone T := by
    intro C D h z hz
    obtain ⟨hC,a,ha,hb⟩ := hz
    exact ⟨hC.trans_le h,a,ha,hb.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩
  have hd : Directed (· ⊆ ·) (fun C => interior (T C)) :=
    fun C D => ⟨max C D,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨C,hC⟩ := hs.elim_directed_cover _ (fun _ => isOpen_interior) hcov hd
  obtain ⟨δ,hδ,hsub⟩ := hs.exists_cthickening_subset_open isOpen_interior hC
  refine ⟨δ,max C 1,hδ,lt_max_of_lt_right one_pos,?_⟩
  intro p hp s y h₁ h₂
  have he : (p,(0:ℝ × ℝ × ℝ),p) ∈ S := ⟨p,hp,rfl⟩
  have ht : dist (p,s,y) (p,(0:ℝ × ℝ × ℝ),p) ≤ δ := by
    rw [Prod.dist_eq,dist_self,Prod.dist_eq,dist_zero_right,dist_eq_norm]
    exact max_le hδ.le (max_le h₁ h₂)
  exact (hm (le_max_left C 1) (interior_subset (hsub
    (mem_cthickening_of_dist_le _ _ _ _ he ht)))).2

end Glass.Interaction12
