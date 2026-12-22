import Next.RightVelocity
import Next.GasContinuous

/-! §§8.1,8.4. Uniform estimates for the acoustic velocity and the
d-family component, with the set of launched labels held fixed. -/
noncomputable section
open Set Metric Real
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {γ w r δ C K D : ℝ} {φ H₀ : ℝ → ℝ}

theorem SpeedRange.speed_lip (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ)
      (v v' : SliceState L κ ν), positiveTotal v.2.1 ≤ δ → positiveTotal v'.2.1 ≤ δ →
      v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      v'.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ∀ σ : ℝ, (σ = -1 ∨ σ = 1) → ∀ x y m m' e e' : ℝ,
      |m| ≤ δ → |m'| ≤ δ → |e| ≤ δ → |e'| ≤ δ →
      |sliceSpeed γ H₀ φ w Z Y S t v σ x m e - sliceSpeed γ H₀ φ w Z Y S t v' σ y m' e'| ≤
        A * (dist v v' + dist x y + |m-m'| + |e-e'|) := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨A,hA,ha⟩ := h.moving_lip L κ ν hg hc hφ hw
  have hD := h.lip_pos
  refine ⟨D * max A 1,by positivity,?_⟩
  intro Z Y S t v v' hv hv' hm hm' σ hσ x y m m' e e' hi hi' he he'
  have hn := (h.physical_near hp hc hφ hw Z Y S t v hv hm x).2
  have hn' := (h.physical_near hp hc hφ hw Z Y S t v' hv' hm' y).2
  refine (h.lip σ hσ _ _ m m' e e' hn hn' hi hi' he he').trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add ((ha Y S Z t v v' hv hv' hm hm' x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _)))
    (le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _))

theorem SpeedRange.right_lip (h : SpeedRange γ r δ C K D)
    (L : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν] (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ)
      (τ : κ → ℝ) (a t : ℝ) (v v' : SliceState L κ ν),
      positiveTotal v.2.1 ≤ δ → positiveTotal v'.2.1 ≤ δ →
      v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      v'.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r →
      ∀ i, |rightVelocity γ H₀ φ w Z Y S τ a t v i -
        rightVelocity γ H₀ φ w Z Y S τ a t v' i| ≤ A * dist v v' := by
  obtain ⟨A,hA,ha⟩ := h.speed_lip L κ ν hg hc hφ hw
  have hz : |(0:ℝ)| ≤ δ := by simpa using h.mass.le
  refine ⟨A * 3,by positivity,?_⟩
  intro Z Y S τ a t v v' hv hv' hm hm' i
  have hx : dist (v.1.2 i) (v'.1.2 i) ≤ dist v v' := by
    rw [Real.dist_eq]
    exact centreAt_dist Y v v' (ld i)
  have hs := ha Z Y S t v v' hv hv' hm hm' (-1) (Or.inl rfl)
  rw [mul_assoc,rightVelocity,rightVelocity]
  split
  · have hd : |max (v.2.1 (ld i)) 0 - max (v'.2.1 (ld i)) 0| ≤ dist v v' := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [← Real.dist_eq]
      refine (dist_le_pi_dist v.2.1 v'.2.1 (ld i)).trans ?_
      exact (show dist v.2.1 v'.2.1 ≤ dist v.2 v'.2 from le_max_left _ _).trans
        (le_max_right _ _)
    have hb (z : SliceState L κ ν) (hi : positiveTotal z.2.1 ≤ δ) :
        |max (z.2.1 (ld i)) 0| ≤ δ := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact (balance_le_total z (ld i)).trans hi
    refine (hs _ _ _ _ _ _ (hb v hv) (hb v' hv') hz hz).trans
      (mul_le_mul_of_nonneg_left ?_ hA.le)
    rw [dist_sub_right,sub_self,abs_zero]
    linarith only [hd,hx]
  split
  · rw [sub_self,abs_zero]
    positivity
  · refine (hs _ _ _ _ _ _ hz hz hz hz).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    rw [sub_self,abs_zero]
    linarith only [hx,dist_nonneg (x := v) (y := v')]

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem SliceRange.sliceSpeed_continuous {p : Glass.State} (h : SliceRange γ p r δ C)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ δ) (hm : v.2.2 ∈ closedBall (stateMatrix γ p) r)
    (σ : ℝ) {x m e : (Fin L → ℝ) × ℝ → ℝ}
    (hx : Continuous x) (hi : Continuous m) (he : Continuous e) :
    Continuous (fun q : (Fin L → ℝ) × ℝ =>
      sliceSpeed γ H₀ φ w q.1 Y S q.2 v σ (x q) (m q) (e q)) := by
  let f := fun q : (Fin L → ℝ) × ℝ => ((q.1,q.2,v),x q)
  let u := fun q : (Fin L → ℝ) × ℝ => sliceProfile γ H₀ φ w q.1 Y S q.2 v (x q)
  have hf : Continuous f :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).prodMk hx
  have hu : Continuous u := (h.continuousOn hg hc hφ hw Y S le_rfl).comp_continuous hf
    (fun _ => ⟨⟨hv,hm⟩,mem_univ _⟩)
  have hp (q) : Physical γ (u q) :=
    (h.estimates hc hφ hw q.1 Y S q.2 v δ hv le_rfl hm).2.2.2.physical (x q)
  have hq := ((pressure_smooth γ).continuousOn.comp_continuous hu hp).log
    (fun q => (hp q).2.ne')
  have hs := (entropy_smooth hg).continuousOn.comp_continuous hu hp
  have hχ : Continuous (chi γ) := by unfold chi; fun_prop
  have ha : Continuous (fun q => acousticC γ (log (pressure γ (u q))) (entropy γ (u q))) := by
    unfold acousticC cOut
    exact continuous_const.mul
      ((continuous_const.mul (continuous_const.add hq)).sub (hs.div_const _)).rexp
  simp only [sliceSpeed,acousticVelocity_eq]
  exact ((continuous_const.mul ha).mul (hχ.comp (continuous_const.mul hi))).mul he.neg.rexp

theorem SpeedRange.right_continuous (h : SpeedRange γ r δ C K D)
    (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ) (a : ℝ) (v : SliceState L κ ν)
    (hv : positiveTotal v.2.1 ≤ δ)
    (hm : v.2.2 ∈ closedBall (stateMatrix γ (reference γ)) r) (i : κ) :
    Continuous (fun q : (Fin L → ℝ) × ℝ => rightVelocity γ H₀ φ w q.1 Y S τ a q.2 v i) := by
  by_cases hi : i ∈ S
  · simp only [rightVelocity,ite_eq_left hi]
    exact h.sliceSpeed_continuous hg hc hφ hw Y S v hv hm (-1)
      continuous_const continuous_const continuous_const
  simp only [rightVelocity,ite_eq_right hi]
  by_cases ha : a < τ i
  · simp only [ite_eq_left ha]
    exact continuous_const
  simp only [ite_eq_right ha]
  exact h.sliceSpeed_continuous hg hc hφ hw Y S v hv hm (-1)
    continuous_const continuous_const continuous_const

end Glass.LeafTable
