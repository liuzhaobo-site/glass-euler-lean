import TraceFive12
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open Walk12 Walk12.Chain Initial12 Interaction12 New12

variable {γ b δ ε D C B L V η r c : ℝ} {K : Set Point} {n m : ℕ}
  {d : TrainData n c b}

theorem joint_clear (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ α C B L R Z J : ℝ, 0 < α ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 1 ≤ R ∧ 0 < Z ∧ 0 < J ∧ R = scale C D L B ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (d : TrainData n c b),
    0 < b → b ≤ α → b ≤ c → c ≤ 1 → (D+4)*R*√c ≤ 1/256 →
    Near 1 (reference γ) (c*b) f →
    let g := fun x => New12.train γ b d.w d.z f (x-3)
    let V := B*initialSize (reference γ) f
    let r := R*√c*b
    ∃ (U W : Path) (Y : ℝ → ℝ) (F : ℕ → Path) (X : ℕ → ℝ → ℝ) (k : ℕ → ℕ),
      Admissible γ 4 8 U ∧ TimeLip 4 8 U ∧ SliceEq 4 (U 0) g ∧ New12.TrialBounds γ b Z f U ∧
      Admissible γ 6 8 W ∧ (∃ β, Budget 6 8 (reference γ) β W) ∧ (∀ t ∈ Icc 0 8, SliceEq 4 (U t) (W t)) ∧
      Y 0 = 0 ∧ MainMotion γ b r Y ∧ StrictMono k ∧
      (∀ m, Nonempty (Passage d K γ (r*mesh m) ε C L V (mesh m/2) r m (F m) (X m))) ∧
      TendstoUniformlyOn (fun n t => X (k n) t-3) Y atTop (Icc (0:ℝ) 2) ∧
      (∀ ζ : ℝ, 0 < ζ → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 8, l1 6 (F (k n) t) (W t) < ζ) ∧
      ∀ t ∈ Icc 0 2, Clear γ b (J*c*b) ((D+4)*r) (Y t+3) (W t) := by
  obtain ⟨α,C,B,L,R,Z,hα,hC,hB,hL,hR,hZ,hscale,go⟩ := joint H hk
  have hD := H.lip.1
  have hg := H.gas
  have hcoeff := shockCoeff_pos hg
  have h1 : 1 ≤ R := by
    rw [hscale]
    unfold scale coeff
    have h₂ : 0 ≤ (D+1)*(4*L+B+8*C*(8+B)^2) := by positivity
    linarith only [hL,hB,h₂,show 0 ≤ 8*C*(8+B)^2 by positivity]
  let J := (D+1)*(4*L+B+8*C*(8+B)^2)
  refine ⟨min α (min (1/8) (1/(8*shockCoeff γ))),C,B,L,R,Z,J,by positivity,hC,hB,hL,h1,hZ,
    by unfold J; positivity,hscale,?_⟩

  intro n c b f d hb hb' hbc hc hs hf g V r
  obtain ⟨ha,hb₀⟩ := le_min_iff.mp hb'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb₀
  obtain ⟨hr,hr',hcub,hsm⟩ := clear_scale hg hD hb h₁ hbc hc
    ((le_div_iff₀' (by positivity)).mp h₂) h1 hs (rfl : r = _)
  obtain ⟨U,W,Y,F,X,k,hU,hT,hg₀,hbnd,hW,⟨β,hβ⟩,hw,hy,hM,hk',hpass,hx,hlim⟩ :=
    go d hb ha hbc hc hr hf
  refine ⟨U,W,Y,F,X,k,hU,hT,hg₀,hbnd,hW,⟨β,hβ⟩,hw,hy,hM,hk',hpass,hx,hlim,?_⟩
  intro t ht
  have hc' := hb.trans_le hbc
  have hv : 0 ≤ V := mul_nonneg hB.le ENNReal.toReal_nonneg
  have hv' : V ≤ B*(c*b) :=
    mul_le_mul_of_nonneg_left (exact_initial_size (by positivity) hf).2.1 hB.le
  have hh (m : ℕ) := clear_rows H hk (Classical.choice (hpass m)) hB hC hL hb h₁ hc hbc
    (div_le_div_of_nonneg_right (Row.portion m).2 (by norm_num))
    hv hv' (by rw [← hscale]) hr' hcub hsm (by linarith only [hb,mul_le_mul_of_nonneg_right hr hb.le]) t ht
  have ht' : t ∈ Icc (0:ℝ) 8 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  obtain ⟨K',_,hph,hmem⟩ := hW.2.1
  have hx' : Tendsto (fun n => X (k n) t) atTop (𝓝 (Y t+3)) := by
    simpa using (hx.tendsto_at ht).add_const 3
  have hlim' : Tendsto (fun n => l1 6 (F (k n) t) (W t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hlim e he] with m hm
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hm t ht'
  have hclear := clear_limit hg (fun m => (hh (k m)).1) (hβ.2 t ht').1
    ((hmem t ht').mono fun _ hz => hph hz) hlim' hx' (fun m => (hh (k m)).2)
  have hu : (D+1)*(4*L*b^2+V+8*C*(8*b+V)^2) ≤ J*c*b := by
    have he : V ≤ B*b := hv'.trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le hc) hB.le)
    have ha' := pow_le_pow_left₀ (by positivity : 0 ≤ 8*b+V)
      (by linarith only [he] : 8*b+V ≤ (8+B)*b) 2
    rw [mul_pow] at ha'
    have ht₀ : b^2 ≤ c*b := by rw [sq]; exact mul_le_mul_of_nonneg_right hbc hb.le
    have hq := mul_le_mul_of_nonneg_left
      (ha'.trans (mul_le_mul_of_nonneg_left ht₀ (sq_nonneg _))) (by positivity : 0 ≤ 8*C)
    unfold J
    rw [mul_assoc (D+1),mul_assoc (D+1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hv',hq,mul_le_mul_of_nonneg_left ht₀ hL.le]
  exact hclear.mono fun y he => ⟨fun hi => ⟨(he.1 hi).1.trans hu,(he.1 hi).2.trans hu⟩,he.2⟩
end Glass.TrainMesh12



