import CombinedTime12

/-! Consequences of the two matching inequalities on the *actual* incident
trace. Continuity and selection of the incident traces are not assumed in
these estimates. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains FinishStrip12 IncidentStrip12 Stitch12
variable {γ b a c C L R Z H : ℝ} {n j : ℕ} {U : Path} {w f : Profile}
  {q v : Tilt.Plane → ℝ}

theorem EndPiece.sampled (h : EndPiece γ b a C L n U w q v) (hg : 1 < γ) (hn : 0 < n) :
    midSamples n (entropy γ ∘ joined γ b a U q v (S n γ b w) (a+12)) = S n γ b w :=
  (gas_samples hg hn h.stop).2.trans ((gas_samples hg hn h.sol.terminal.1).2.symm.trans h.samples)

structure ForwardPiece (γ b T M K L : ℝ) (n j : ℕ) (f w : Profile) (W : Path) : Prop where
  start : SliceEq 1 (W 0) f
  meas : StripMeasurable 1 T W
  lip : LipBound 1 T K W
  budget : Budget 1 T (reference γ) (M*b) W
  entropy : EntropyBudget γ 1 T (reference γ) (M*j*b^3) W
  stop : StationaryTrace γ (W T)
  samples : midSamples n (Glass.entropy γ ∘ W T) = S n γ b w
  error : Error γ T (L/(n+1:ℝ)) W

theorem ForwardPiece.limit {m : ℕ → ℕ} {T K M : ℝ} {w : ℕ → Profile} {W : ℕ → Path}
    (hm : Tendsto m atTop atTop) (hp : ∀ i, ForwardPiece γ b T M K L (m i) j f (w i) (W i)) :
    ForwardApprox γ T f W := by
  refine ⟨?_,fun i => (hp i).meas,⟨K,fun _ => 0,tendsto_const_nhds,?_⟩,?_,?_⟩
  · refine (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun i => ?_)
    change 0 = l1 1 (W i 0) f
    rw [l1_of_eq (hp i).start (show SliceEq 1 f f from EventuallyEq.rfl)]
    simp [l1]
  · intro i s hs t ht
    rw [add_zero]
    exact (hp i).lip s hs t ht
  · exact fun k _ hφ => (Error.limit hm (fun i => (hp i).error) hφ).1 k
  · exact fun _ hφ => (Error.limit hm (fun i => (hp i).error) hφ).2

private theorem sal_integrable {D ρ : ℝ} (hf : Near 1 (reference γ) ρ f)
    (he : Ent γ D f) : IntegrableOn (sal γ f) (Ioo 0 1) := by
  have : IsFiniteMeasure (dx 1) := by unfold dx; infer_instance
  refine (integrable_const (μ := dx 1) (D+|entropy γ (reference γ)|)).mono'
    ((entropy_measurable γ).comp_aemeasurable hf.1.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [he] with x hx
  rw [Real.norm_eq_abs]
  have h := abs_sub_le (entropy γ (f x)) (entropy γ (reference γ)) 0
  rw [sub_zero,sub_zero] at h
  exact h.trans (add_le_add hx le_rfl)


private theorem bound_scale (hg : 1 < γ) (hj : 0 < j) (hb : 0 < b) (hb' : b ≤ 1)
    (hC : 0 < C) (hZ : 0 < Z) (hH : 0 < H) {B : ℝ} (hB : 0 < B) :
    let M := 4*Z+2*B+C+H+gain γ
    4*(Z*b)+2*(B*b)+C*b^6 ≤ M*b ∧
    H*j*b^3 ≤ M*j*b^3 ∧
    H*j*b^3+gain γ*b^3+C*b^6 ≤ M*j*b^3 := by
  intro M
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from hj)
  have hg' : 0 < gain γ := by have := shockCoeff_pos hg; unfold gain; positivity
  have hb₃ : b^3 ≤ b := by
    rw [show 3 = 2+1 from rfl,pow_succ]
    exact mul_le_of_le_one_left hb.le (pow_le_one₀ hb.le hb')
  have hb₆ : b^6 ≤ b^3 := by
    rw [show 6 = 3+3 from rfl,pow_add]
    exact mul_le_of_le_one_left (by positivity) (hb₃.trans hb')
  have hM : 4*Z+2*B+C ≤ M := by unfold M; linarith
  have hM' : H+gain γ+C ≤ M := by unfold M; linarith
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hb.le)
    linarith only [mul_le_mul_of_nonneg_left (hb₆.trans hb₃) hC.le]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show H ≤ M by linarith)
      (Nat.cast_nonneg j)) (show 0 ≤ b^3 by positivity)
  have hgj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' hg'.le)
    (show 0 ≤ b^3 by positivity)
  have hCj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' hC.le)
    (show 0 ≤ b^3 by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM' (Nat.cast_nonneg j)) (show 0 ≤ b^3 by positivity))
  linarith only [hgj,hCj,mul_le_mul_of_nonneg_left hb₆ hC.le]

set_option maxHeartbeats 500000 in
theorem end_bounds (hg : 1 < γ) (hZ : 0 < Z) (hH : 0 < H) (hC : 0 < C) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧
    ∀ b : ℝ, 0 < b → ∃ K : ℝ,
    ∀ {n j : ℕ} {U : Path} {a c L R : ℝ} {w f : Profile} {q v : Tilt.Plane → ℝ},
    0 < n → 0 < j → 0 ≤ a → b ≤ c → 0 < c → c ≤ ε →
    SliceEq 1 (U 0) f → Admissible γ 1 (a+8) U →
    Budget 1 (a+8) (reference γ) (Z*b) U →
    EntropyBudget γ 1 (a+8) (reference γ) (H*j*b^3) U →
    Near 1 (reference γ) (c*b) w → Ent γ (H*j*b^3) w →
    Grid γ b c R n w → EndPiece γ b a C L n U w q v →
    ForwardPiece γ b (a+12) M K L n j f w (joined γ b a U q v (S n γ b w)) := by
  obtain ⟨δ,hδ,hs⟩ := small hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,D,hρ,hD,hL⟩ := time_lip hg hp
  obtain ⟨B,hB,hr⟩ := IncidentStrip12.budget hg hC
  have hβ := beta_pos hg
  have hg' : 0 < gain γ := by have := shockCoeff_pos hg; unfold gain; positivity
  let M := 4*Z+2*B+C+H+gain γ
  refine ⟨min δ (min (beta γ/512) (min (1/8) (ρ/Z))),M,by positivity,by unfold M; positivity,?_⟩
  intro b hb
  refine ⟨D*(Z*b)+(Z*b+B*b)*chi γ b+C*b^6,?_⟩
  intro n j U a c L R w f q v hn hj ha hbc hc hc' hi hu hz he hw hE grid endp
  simp only [le_min_iff] at hc'
  have hb' := hbc.trans hc'.2.2.1
  have hb1 : b ≤ 1 := by linarith
  have hsm := hs hn hb hb1 hc hc'.1 hw
  have hm := hsm.grid hg hb hb' hc hc'.2.1 grid.2
  have hv := (hr hb hb' hsm hm endp.sol).1
  have hl : LipBound 1 (a+8) (D*(Z*b)) U :=
    hL 1 (a+8) (Z*b) one_pos (by linarith) (mul_pos hZ hb)
      ((le_div_iff₀' hZ).mp (hbc.trans hc'.2.2.2)) U hu hz
  have hjb := bound_scale hg hj hb hb1 hC hZ hH hB
  refine ⟨EventuallyEq.trans endp.start hi,joined_meas hm endp.sol ha hu,
    joined_lip hm endp.sol ha hC (mul_pos hZ hb) (mul_pos hB hb).le (mul_pos hD (mul_pos hZ hb)).le hz hv hl,
    budget_mono (joined_budget hm endp.sol ha hC (mul_pos hZ hb) (mul_pos hB hb).le
      (mul_pos hD (mul_pos hZ hb)).le hz hv hl) hjb.1,?_,endp.stationary,endp.sampled hg hn,endp.error⟩
  exact joined_entropy hm ha hjb.2.1 he fun p h =>
    (entropy_bound hg hn hb hb' hsm (sal_integrable hw hE) hE endp.sol p h).trans hjb.2.2

end Glass.Green12
