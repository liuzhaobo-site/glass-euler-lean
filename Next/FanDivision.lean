import Next.SpaceWave
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Real Set
noncomputable section
namespace Glass

variable {γ : ℝ}

/-- Spatial parameter on the isentropic integral curve. -/
def simpleStep (γ ε σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (simpleQ ε p.1 σ, simpleV γ ε p.1 p.2.1 p.2.2 σ, p.2.2)

theorem simpleStep_add (γ ε x y : ℝ) (p : ℝ × ℝ × ℝ) :
    simpleStep γ ε y (simpleStep γ ε x p) = simpleStep γ ε (x+y) p := by
  have he : simpleQ ε (simpleQ ε p.1 x) y = simpleQ ε p.1 (x+y) := by
    simp [simpleQ,mul_add,add_assoc]
  simp only [simpleStep,simpleV,he,Prod.mk.injEq,true_and,and_true]
  ring

/-- The incident-to-outgoing parameter has to be reversed for the positive
family. In spatial order the step on the integral curve is σ for both. -/
theorem spaceWave_simple (hg : 1 < γ) {i : Fin 3} (hi : i = 0 ∨ i = 2)
    {σ : ℝ} (hs : 0 ≤ σ) (p : ℝ × ℝ × ℝ) :
    spaceWave γ i σ p = simpleStep γ (if i = 0 then -1 else 1) σ p := by
  rcases hi with rfl|rfl
  · rw [spaceWave_left_iff hg,waveState_simple hg (Or.inl rfl) _ _ _ (neg_nonpos.mpr hs)]
    simp [simpleStep]
  · rw [spaceWave_right_iff hg,waveState_simple hg (Or.inr rfl) _ _ _ (neg_nonpos.mpr hs)]
    have he : simpleStep γ 1 (-σ) (simpleStep γ 1 σ p) = p := by
      rw [simpleStep_add,add_neg_cancel]
      simp [simpleStep]
    simpa [simpleStep] using congrArg (fun q => gasState γ q.1 q.2.1 q.2.2) he

theorem spaceWave_add (hg : 1 < γ) (i : Fin 3) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : ℝ × ℝ × ℝ) :
    spaceWave γ i y (spaceWave γ i x p) = spaceWave γ i (x+y) p := by
  by_cases h : i = 1
  · subst i
    simp [spaceWave,add_assoc]
  have hi : i = 0 ∨ i = 2 := by omega
  rw [spaceWave_simple hg hi hy,spaceWave_simple hg hi hx,
    spaceWave_simple hg hi (add_nonneg hx hy),simpleStep_add]

def fanSpeed (γ : ℝ) (i : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ :=
  if i = 1 then 0 else (if i = 0 then -1 else 1) * acousticC γ p.1 p.2.2

theorem fanSpeed_strictMono (hg : 1 < γ) {i : Fin 3} (hi : i = 0 ∨ i = 2)
    (p : ℝ × ℝ × ℝ) :
    StrictMonoOn (fun x => fanSpeed γ i (spaceWave γ i x p)) (Ici 0) := by
  let ε : ℝ := if i = 0 then -1 else 1
  have he : ε^2 = 1 := by unfold ε; split <;> norm_num
  have h : StrictMono (fun x => ε * acousticC γ (simpleQ ε p.1 x) p.2.2) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(simple_speed_deriv γ he _ _ x).deriv]
    exact mul_pos (by linarith [(alpha_bounds hg).2]) (acousticC_pos hg _ _)
  intro x hx y hy hxy
  have hn : i ≠ 1 := by omega
  change fanSpeed γ i (spaceWave γ i x p) < fanSpeed γ i (spaceWave γ i y p)
  rw [spaceWave_simple hg hi hx,spaceWave_simple hg hi hy]
  simp only [fanSpeed,ite_eq_right hn]
  exact h hxy

/-- Equal steps of length at most ε, including zero total strength.
The state indexed by n is the exact unsplit endpoint. -/
theorem fan_division (hg : 1 < γ) (i : Fin 3) (p : ℝ × ℝ × ℝ)
    {σ ε : ℝ} (hs : 0 ≤ σ) (he : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      let d := σ / (n : ℝ)
      let P := fun k : ℕ => spaceWave γ i ((k : ℝ)*d) p
      d ∈ Icc 0 ε ∧ P 0 = p ∧ P n = spaceWave γ i σ p ∧
      (∀ k < n, P (k+1) = spaceWave γ i d (P k)) ∧
      (0 < σ → (i = 0 ∨ i = 2) → StrictMono (fun k => fanSpeed γ i (P k))) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (σ / ε)
  have hn' : 0 < (n : ℝ) := (div_nonneg hs he.le).trans_lt hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  refine ⟨n,hn₀,?_⟩
  intro d P
  have hd : 0 ≤ d := div_nonneg hs hn'.le
  refine ⟨⟨hd,?_⟩,?_,?_,?_,?_⟩
  · exact ((div_lt_iff₀ hn').mpr ((div_lt_iff₀ he).mp hn |>.trans_eq (mul_comm _ _))).le
  · simp [P,spaceWave_zero hg]
  · simp [P,d,mul_div_cancel₀ _ hn'.ne']
  · intro k _
    unfold P
    rw [spaceWave_add hg i (mul_nonneg (Nat.cast_nonneg k) hd) hd,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  · intro hσ hi k l hkl
    exact fanSpeed_strictMono hg hi p (mul_nonneg (Nat.cast_nonneg k) hd)
      (mul_nonneg (Nat.cast_nonneg l) hd)
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkl) (div_pos hσ hn'))

end Glass
