import Next.TiltBootstrap

/-! §6.2. Two-sided variation from the tilted initial line at fixed position. -/
namespace Glass.Tilt

variable {γ q₀ v₀ a t T d r δ m : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem strip_range (hg : 1 < γ) (hr : 0 < r) (hrd : r < d) (hm : 0 < m)
    (hs : Antitone S)
    (he : ∀ p ∈ strip a 1 t T d r, AcousticAt γ q v S p ∧ 1 / sound γ q S p < r)
    (ha : ∀ p ∈ strip a 1 t T d r, m + δ ≤ zGap γ q₀ (S p.1))
    (hb : ∀ i, ∀ p ∈ strip a 1 t T d r, t-d*(p.1-a) = p.2 →
      |deviation γ q₀ v₀ q v S i p| ≤ δ) :
    ∀ p ∈ strip a 1 t T d r,
      |v (p.2,p.1) - v (t-d*(p.1-a),p.1)| ≤ 2*δ ∧
      |q (p.2,p.1) - q (t-d*(p.1-a),p.1)| ≤ 2*δ / (alpha γ*m) := by
  intro p hp
  let p' : Plane := (p.1,t-d*(p.1-a))
  have hp' : p' ∈ strip a 1 t T d r := ⟨hp.1,le_rfl,hp.2.1.trans hp.2.2⟩
  obtain ⟨hv,hq⟩ := gap_deviation hg (fun i => deviation_bound hg hr hrd hs he hb i p hp)
  obtain ⟨hv',hq'⟩ := gap_deviation hg (fun i => hb i p' hp' rfl)
  dsimp only [p'] at hv' hq'
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [two_mul]
    exact (abs_sub_le _ v₀ _).trans (add_le_add hv (by rwa [abs_sub_comm]))
  · linarith only [(strip_gap hg hr hrd hm hs he ha hb p hp).2]
  · refine gap_pressure (S := S p.1) hg hm ((abs_nonneg _).trans hv) ?_ ?_
    · linarith only [ha p hp,(abs_le.mp hq').1]
    · linarith only [(abs_le.mp hq).2,(abs_le.mp hq').1]

end Glass.Tilt
