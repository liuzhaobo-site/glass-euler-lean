import Next.CutoffExtend
import Next.CompactField
import Next.DiagonalLocal

open Set
namespace Glass.Tilt
variable {F : Velocities} {M : ℝ}

/-- The global extension is irrelevant once all three arguments remain in K. -/
theorem compact_diagonal (K : Bool → Set (ℝ × ℝ × ℝ))
    (hK : ∀ i, IsCompact (K i))
    (hf : ∀ i x, x ∈ K i → ContDiffAt ℝ 1 (F i) x) (hm : 1 ≤ M) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧ ∀ w : Bool → ℝ → ℝ,
      (∀ i, ContDiff ℝ 1 (w i)) → (∀ i, UniformContinuous (fderiv ℝ (w i))) →
      (∃ B : ℝ, ∀ i x, |w i x| ≤ B) → (∀ i x, ‖fderiv ℝ (w i) x‖ ≤ M-1) →
      ∃ z : Bool → ℝ × ℝ → ℝ, (∀ i x, z i (0,x) = w i x) ∧
        ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-h) h →
          (∀ i, ContDiffAt ℝ 1 (z i) p) ∧ (∀ i, |z i p - w i p.2| ≤ C*|p.1|) ∧
          ((∀ i, pointArgs z i p ∈ K i) → diagonalAt F z p) := by
  choose G hG hk he using fun i => cutoff_extend (hK i) (hf i)
  have h₀ := fun i => compact_field (hG i) (hk i)
  choose B hB hD using fun i => (h₀ i).2
  let A := max (B false) (B true)
  have ha : 0 < A := (hB false).trans_le (le_max_left _ _)
  have hab (i : Bool) : B i ≤ A := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨h,hh,hflow⟩ := diagonal_local ha hm hG (fun i => (h₀ i).1)
    (fun i p => (hD i p).1.trans (hab i)) (fun i p => (hD i p).2.trans (hab i))
  refine ⟨h,M*A,hh,mul_pos (zero_lt_one.trans_le hm) ha,?_⟩
  intro w hw hu hb hd
  obtain ⟨z,hz,hz'⟩ := hflow w hw hu hb hd
  refine ⟨z,hz,?_⟩
  intro p hp
  obtain ⟨hd',hb'⟩ := hz' p hp
  refine ⟨fun i => (hd' i).1,hb',?_⟩
  intro hvalid i
  rw [← he i (hvalid i)]
  exact hd' i

end Glass.Tilt

