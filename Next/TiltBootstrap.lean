import Next.TiltImprovement

open Real Set
namespace Glass.Tilt

variable {γ q₀ v₀ a b t T d r δ m : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}

theorem gap_deviation (hg : 1 < γ) {p : Plane}
    (h : ∀ i, |deviation γ q₀ v₀ q v S i p| ≤ δ) :
    |v (p.2,p.1) - v₀| ≤ δ ∧
    |zGap γ (q (p.2,p.1)) (S p.1) - zGap γ q₀ (S p.1)| ≤ δ := by
  have hp := h true
  have hm := h false
  simp only [deviation,zInvariant_eq hg,orientation,ite_true,Bool.false_eq_true,ite_false,
    abs_le] at hp hm ⊢
  constructor <;> constructor <;> linarith only [hp,hm]

theorem strip_gap (hg : 1 < γ) (hr : 0 < r) (hrd : r < d) (hm : 0 < m)
    (hs : Antitone S)
    (he : ∀ p ∈ strip a 1 t T d r, AcousticAt γ q v S p ∧ 1 / sound γ q S p < r)
    (ha : ∀ p ∈ strip a 1 t T d r, m + δ ≤ zGap γ q₀ (S p.1))
    (hb : ∀ i, ∀ p ∈ strip a 1 t T d r, t-d*(p.1-a) = p.2 →
      |deviation γ q₀ v₀ q v S i p| ≤ δ) :
    ∀ p ∈ strip a 1 t T d r, |v (p.2,p.1) - v₀| ≤ δ ∧
      q (t-d*(p.1-a),p.1) - q (p.2,p.1) ≤ 2*δ / (alpha γ*m) := by
  intro p hp
  let p' : Plane := (p.1,t-d*(p.1-a))
  have hp' : p' ∈ strip a 1 t T d r := ⟨hp.1,le_rfl,hp.2.1.trans hp.2.2⟩
  obtain ⟨hv,hq⟩ := gap_deviation hg (fun i => deviation_bound hg hr hrd hs he hb i p hp)
  have hr' := (gap_deviation hg (fun i => hb i p' hp' rfl)).2
  dsimp only [p'] at hr'
  refine ⟨hv,gap_pressure (S := S p.1) hg hm ((abs_nonneg _).trans hv) ?_ ?_⟩
  · linarith only [ha p hp,(abs_le.mp hq).1]
  · linarith only [(abs_le.mp hr').2,(abs_le.mp hq).1]

theorem tighten_speed (hg : 1 < γ) (hr : 0 < r) (hrd : r < d) (hm : 0 < m)
    (hs : Antitone S) (h₁ : 0 < b) (h₂ : b ≤ 1/4) (hδ : 2*δ/(alpha γ*m) ≤ b/32)
    (he : ∀ p ∈ strip a 1 t T d r, AcousticAt γ q v S p ∧ 1 / sound γ q S p < r)
    (ha : ∀ p ∈ strip a 1 t T d r, m + δ ≤ zGap γ q₀ (S p.1))
    (hb : ∀ i, ∀ p ∈ strip a 1 t T d r, t-d*(p.1-a) = p.2 →
      |deviation γ q₀ v₀ q v S i p| ≤ δ)
    (hj : ∀ x ≤ 1, ∃ e ∈ Icc (b/2) (2*b),
      acousticC γ (q (t-d*(x-a),x)) (S x) * chi γ (-e) = chi γ b) :
    ∀ p ∈ strip a 1 t T d r, 1 / sound γ q S p < (1-b/32)/chi γ b := by
  intro p hp
  obtain ⟨e,he',hv⟩ := hj _ hp.1
  exact improved_gap hg h₁ h₂ ((half_pos h₁).trans_le he'.1) he'.1 he'.2 hv
    (((strip_gap hg hr hrd hm hs he ha hb p hp).2).trans hδ)

end Glass.Tilt
