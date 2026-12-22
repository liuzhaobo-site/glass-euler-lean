import Next.DiagonalUnique
import Next.LeftCone
import Next.CompactDiagonal
import Mathlib.Analysis.Calculus.MeanValue

open Set
namespace Glass.Tilt
variable {K : Set Plane} {F : Velocities} {z w : Bool → Plane → ℝ}

theorem profile_argument_image (hk : IsCompact K)
    (hz : ∀ p ∈ K, diagonalAt F z p) (i : Bool) :
    IsCompact (pointArgs z i '' K) := by
  have hc (j : Bool) : ContinuousOn (z j) K :=
    fun p hp => (hz p hp j).1.continuousAt.continuousWithinAt
  exact hk.image_of_continuousOn
    (continuous_snd.continuousOn.prodMk ((hc i).prodMk (hc (!i))))

theorem velocity_extension (hk : IsCompact K)
    (hz : ∀ p ∈ K, diagonalAt F z p) (hw : ∀ p ∈ K, diagonalAt F w p)
    (hf : ∀ i, ∀ p ∈ K, ContDiffAt ℝ 1 (F i) (pointArgs z i p) ∧
      ContDiffAt ℝ 1 (F i) (pointArgs w i p)) :
    ∃ G : Velocities, ∃ A : ℝ, 0 < A ∧
      (∀ i x y, dist (G i x) (G i y) ≤ A * dist x y) ∧
      (∀ i, ∀ p ∈ K, G i (pointArgs z i p) = F i (pointArgs z i p) ∧
        G i (pointArgs w i p) = F i (pointArgs w i p)) := by
  let s := fun i => (pointArgs z i '' K) ∪ (pointArgs w i '' K)
  have hK (i) : IsCompact (s i) := (profile_argument_image hk hz i).union
    (profile_argument_image hk hw i)
  have hs (i : Bool) : ∀ x ∈ s i, ContDiffAt ℝ 1 (F i) x := by
    rintro x (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact (hf i p hp).1
    · exact (hf i p hp).2
  choose G hG hkd he using fun i => cutoff_extend (hK i) (hs i)
  choose B hB hD using fun i => (compact_field (hG i) (hkd i)).2
  let A := max (B true) (B false)
  have hle (i : Bool) : B i ≤ A := by
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine ⟨G,A,(hB true).trans_le (hle true),?_,?_⟩
  · intro i x y
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    exact (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ × ℝ))).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => (hG i).differentiable one_ne_zero p)
      (fun p _ => (hD i p).2.trans (hle i)) (mem_univ y) (mem_univ x)
  · exact fun i p hp => ⟨he i (Or.inl ⟨p,hp,rfl⟩),he i (Or.inr ⟨p,hp,rfl⟩)⟩

theorem cone_unique {a b T V : ℝ} (hv : 0 ≤ V)
    (hz : ∀ p ∈ leftCone a b T V, diagonalAt F z p)
    (hw : ∀ p ∈ leftCone a b T V, diagonalAt F w p)
    (hf : ∀ i, ∀ p ∈ leftCone a b T V, ContDiffAt ℝ 1 (F i) (pointArgs z i p) ∧
      ContDiffAt ℝ 1 (F i) (pointArgs w i p))
    (hb : ∀ i, ∀ x ∈ Icc a b, z i (0,x) = w i (0,x))
    (hs : ∀ i, ∀ p ∈ leftCone a b T V, (F i (pointArgs z i p)).1 ∈ Icc 0 V) :
    ∀ i, EqOn (z i) (w i) (leftCone a b T V) := by
  let K := leftCone a b T V
  have hk : IsCompact K := leftCone_compact hv
  obtain ⟨G,A,hA,hl,he⟩ := velocity_extension hk hz hw hf
  have hbound (i : Bool) : ∃ J, ∀ p ∈ K, ‖fderiv ℝ (w i) p (0,1)‖ ≤ J := by
    apply hk.exists_bound_of_continuousOn
    intro p hp
    exact (((hw p hp i).1.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  choose J hJ using hbound
  refine diagonal_unique (F := G) (B := {p | p.1 = 0}) hA.le
    (le_max_left 0 (max (J true) (J false))) hk hl ?_ ?_ ?_ ?_ ?_
  · intro p hp i
    rw [(he i p hp).1]
    exact hz p hp i
  · intro p hp i
    rw [(he i p hp).2]
    exact hw p hp i
  · intro i p hp
    rw [← Real.norm_eq_abs]
    refine (hJ i p hp).trans (le_trans ?_ (le_max_right _ _))
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  · rintro i ⟨t,x⟩ hp ht
    change t = 0 at ht
    subst t
    exact hb i x (by simpa only [mul_zero,add_zero] using hp.2)
  · intro i p hp hn
    rw [(he i p hp).1]
    exact leftCone_in hp (lt_of_le_of_ne hp.1.1 (Ne.symm hn)) (hs i p hp)

end Glass.Tilt

