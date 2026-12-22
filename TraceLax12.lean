import TraceState12

/-! The local Lax inequalities use the actual acoustic speeds.
The stationary alternative explicitly preserves pressure and velocity. -/
noncomputable section
open MeasureTheory Set Real
namespace Glass.JumpSign12
open New12
variable {γ L T s : ℝ} {u v : State} {U : Path}

def LaxOrContact (γ : ℝ) (u v : State) (s : ℝ) : Prop :=
  (s = 0 ∧ v 1 = u 1 ∧ pressure γ v = pressure γ u) ∨
  (s < 0 ∧ -√(γ * pressure γ v / v 0) < s ∧ s < -√(γ * pressure γ u / u 0)) ∨
  (0 < s ∧ √(γ * pressure γ v / v 0) < s ∧ s < √(γ * pressure γ u / u 0))

theorem lax_or_contact_iff (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (hne : u ≠ v) (hr : s • (v-u) = flux γ v - flux γ u) :
    LaxOrContact γ u v s ↔
      s = 0 ∨ Liu γ u s (log (pressure γ v) - log (pressure γ u)) := by
  by_cases hs : s = 0
  · rw [hs,zero_smul] at hr
    have he := sub_eq_zero.mp hr.symm
    have h₁ : -(v 1) = -(u 1) := congrArg (fun w : State => w 0) he
    have h₂ : pressure γ v = pressure γ u := congrArg (fun w : State => w 1) he
    exact iff_of_true (Or.inl ⟨hs,neg_inj.mp h₁,h₂⟩) (Or.inl hs)
  rw [or_iff_right hs]
  have hL := liu_entropy hg hu hv hne hs hr
  constructor
  · intro h
    have ha := (rh_jump hg hu hv hne hs hr).2.1
    apply hL.2.mpr
    rcases h with h|h|h
    · exact (hs h.1).elim
    · rw [abs_of_neg h.1] at ha
      refine mul_neg_of_neg_of_pos h.1 ((shockSpeed_strictMono hg hu).lt_iff_lt.mp ?_)
      rw [← ha,shockSpeed,chi_zero,mul_one]
      linarith only [h.2.2]
    rw [abs_of_pos h.1] at ha
    refine mul_neg_of_pos_of_neg h.1 ((shockSpeed_strictMono hg hu).lt_iff_lt.mp ?_)
    rw [← ha,shockSpeed,chi_zero,mul_one]
    exact h.2.2
  intro h
  exact Or.inr (by
    simpa only [shockSpeed,chi_zero,mul_one] using lax_sandwich hg hu hv hne hs hr
      ((jump_all_pairs hg hu hv hr).mp (hL.1.mp h)))

def LaxAE (γ L T : ℝ) (U : Path) : Prop :=
  ∀ᵐ z ∂lengthOn univ, z ∈ strip L T →
    ∀ (u v : State) (s : ℝ), u ≠ v →
      Tangent U z (frontPath s (1-s) u v) → LaxOrContact γ u v s

theorem lax_iff_liu (hg : 1 < γ) (hu : Conserved γ L T U) :
    LaxAE γ L T U ↔ LiuOnly γ L T U := by
  constructor
  · intro h
    filter_upwards [h] with z hz hi u v s hl hr hne hs ht
    exact ((lax_or_contact_iff hg hl hr hne (conserved_rh hu hi ht)).mp
      (hz hi u v s hne ht)).resolve_left hs
  intro h
  filter_upwards [h] with z hz hi u v s hne ht
  obtain ⟨hl,hr⟩ := front_states hu hi ht
  apply (lax_or_contact_iff hg hl hr hne (conserved_rh hu hi ht)).mpr
  exact or_iff_not_imp_left.mpr fun hs => hz hi _ _ _ hl hr hne hs ht

end Glass.JumpSign12
