import Next.MatchPressure
import Next.RiemannStates
import Next.PsiBounds

noncomputable section
open Real Set
namespace Glass

def starContact (γ q₁ v₁ S₁ q₂ v₂ S₂ Q : ℝ) : Prop :=
  flux γ (waveState γ (-1) q₁ v₁ S₁ (Q-q₁)) =
  flux γ (waveState γ 1 q₂ v₂ S₂ (Q-q₂))

def starJump (γ q₁ S₁ q₂ S₂ Q : ℝ) : ℝ :=
  (S₂+jump γ (max (Q-q₂) 0)) - (S₁+jump γ (max (Q-q₁) 0))

variable {γ q₁ q₂ v₁ v₂ S₁ S₂ Q : ℝ}

theorem starContact_iff (hg : 1 < γ) :
    starContact γ q₁ v₁ S₁ q₂ v₂ S₂ Q ↔
    matchPressure γ (exp q₁/acousticC γ q₁ S₁) (exp q₂/acousticC γ q₂ S₂)
      q₁ q₂ Q = v₁-v₂ := by
  unfold starContact waveState matchPressure
  rw [contact_iff hg]
  constructor
  · intro h
    linarith only [h.2]
  · intro h
    constructor <;> linarith only [h]

theorem starJump_bound {D : ℝ} (hb : ∀ s : ℝ, |s| ≤ 1 → |jump γ (max s 0)| ≤ D*|s|)
    (h₁ : |Q-q₁| ≤ 1) (h₂ : |Q-q₂| ≤ 1) :
    |starJump γ q₁ S₁ q₂ S₂ Q| ≤ |S₂-S₁| + D*(|Q-q₁|+|Q-q₂|) := by
  rw [starJump,add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (abs_sub _ _).trans ((add_le_add (hb _ h₂) (hb _ h₁)).trans_eq (by ring))

theorem local_acoustic (hg : 1 < γ) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧
    ∀ q₁ v₁ S₁ q₂ v₂ S₂ : ℝ,
      exp q₁/acousticC γ q₁ S₁ ∈ Icc m M → exp q₂/acousticC γ q₂ S₂ ∈ Icc m M →
      |q₁-q₂| + |v₁-v₂| ≤ δ →
      ∃ Q : ℝ, starContact γ q₁ v₁ S₁ q₂ v₂ S₂ Q ∧
        |Q-q₁| ≤ R ∧ |Q-q₁| ≤ 1 ∧ |Q-q₂| ≤ 1 ∧
        |Q-q₁|+|Q-q₂| ≤ C*(|q₁-q₂|+|v₁-v₂|) ∧
        ∀ w, |w-q₁| ≤ R → starContact γ q₁ v₁ S₁ q₂ v₂ S₂ w → w = Q := by
  obtain ⟨ρ,hρ,hψ⟩ := psi_bounds hg
  have hM' := hm.trans_le hM
  let ε := min 1 ρ
  have he : 0 < ε := lt_min one_pos hρ
  let δ := min (ε/2) (m*(ε/2)/(1+2*M))
  refine ⟨δ,(2+4*M+m)/m,ε/2,by unfold δ; positivity,by positivity,half_pos he,?_⟩
  intro q₁ v₁ S₁ q₂ v₂ S₂ hl hr h
  have hq : |q₁-q₂| ≤ ε/2 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (h.trans (min_le_left _ _))
  have hy : |v₁-v₂| + 2*M*|q₁-q₂| ≤ m*(ε/2) := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 1+2*M)).mp (h.trans (min_le_right _ _))
    linarith only [h₁,abs_nonneg (q₁-q₂),mul_nonneg hM'.le (abs_nonneg (v₁-v₂))]
  obtain ⟨Q,h₁,h₂,hQ,hb,hu⟩ := matchPressure_root (y := v₁-v₂) hg
    (fun s hs => hψ s (hs.trans (min_le_right _ _))) hm hl.1 hr.1 hr.2 hq hy
  refine ⟨Q,(starContact_iff hg).mpr hQ,h₁,h₁.trans ((half_le_self he.le).trans (min_le_left _ _)),
    h₂.trans (min_le_left _ _),?_,fun w hw hw' => hu w hw ((starContact_iff hg).mp hw')⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [hb,abs_nonneg (q₁-q₂),mul_nonneg hM'.le (abs_nonneg (v₁-v₂)),
    mul_nonneg hm.le (abs_nonneg (v₁-v₂))]

end Glass

