import Seeing12
import Paper.Sections.ContactLimit

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open Walk12 Walk12.Chain Initial12 Interaction12 New12

def Clear (γ b u v X : ℝ) (F : Profile) : Prop :=
  ∀ᵐ y ∂dx 6,
    let q := log (pressure γ (F y))
    let S := entropy γ (F y)
    (X < y → |q| ≤ u ∧ |F y 1| ≤ u) ∧
    (y < X → X-y < 3/8 → |q-b| ≤ v ∧
      |S-entropy γ (reference γ)| ≤ v ∧
      |acousticC γ q S - chi γ (2*b)| ≤ 4*v+b^2 ∧ |F y 1-b| ≤ v + velC γ*b^2)

variable {γ b u v x : ℝ} {X : ℕ → ℝ} {F : ℕ → Profile} {f : Profile}

theorem clear_limit (hg : 1 < γ) (hi : ∀ n, Integrable (F n) (dx 6))
    (hf : Integrable f (dx 6)) (hp : ∀ᵐ y ∂dx 6, Physical γ (f y))
    (ht : Tendsto (fun n => l1 6 (F n) f) atTop (𝓝 0)) (hx : Tendsto X atTop (𝓝 x))
    (h : ∀ n, Clear γ b u v (X n) (F n)) : Clear γ b u v x f := by
  obtain ⟨σ,hσ,hs⟩ := trace_subsequence hi hf ht
  unfold Clear at *
  filter_upwards [hs,hp,ae_all_iff.mpr h] with y hy hphys hall
  have hh := (physical_open hg).mem_nhds hphys
  have hq := ((((pressure_smooth γ).contDiffAt hh).log hphys.2.ne').continuousAt.tendsto.comp hy)
  have hS := ((entropy_smooth hg).contDiffAt hh).continuousAt.tendsto.comp hy
  have hV := ((EuclideanSpace.proj 1 : State →L[ℝ] ℝ).continuous.tendsto _).comp hy
  have hX := hx.comp hσ.tendsto_atTop
  constructor
  · intro hd
    have ha := hX.eventually (gt_mem_nhds hd)
    exact ⟨le_of_tendsto hq.abs (ha.mono fun i hi => ((hall (σ i)).1 hi).1),
      le_of_tendsto hV.abs (ha.mono fun i hi => ((hall (σ i)).1 hi).2)⟩
  intro hl hr
  have hc : Continuous (fun p : ℝ × ℝ => acousticC γ p.1 p.2) := by
    simp only [acousticC,cOut,div_eq_mul_inv]
    fun_prop
  have hd := hc.continuousAt.tendsto.comp (hq.prodMk_nhds hS)
  have he := (hX.eventually (lt_mem_nhds hl)).and ((hX.sub_const y).eventually (gt_mem_nhds hr))
  refine ⟨le_of_tendsto (hq.sub_const b).abs ?_,
    le_of_tendsto (hS.sub_const (entropy γ (reference γ))).abs ?_,
    le_of_tendsto (hd.sub_const (chi γ (2*b))).abs ?_,le_of_tendsto (hV.sub_const b).abs ?_⟩
  · exact he.mono fun n hn => ((hall (σ n)).2 hn.1 hn.2).1
  · exact he.mono fun n hn => ((hall (σ n)).2 hn.1 hn.2).2.1
  · exact he.mono fun n hn => ((hall (σ n)).2 hn.1 hn.2).2.2.1
  · exact he.mono fun n hn => ((hall (σ n)).2 hn.1 hn.2).2.2.2

variable {δ ε D C B L V η r c : ℝ} {K : Set Point} {n m : ℕ}
  {d : TrainData n c b}

theorem clear_rows (H : Box γ D ε K) (hk : IsCompact K)
    {U : Path} {Y : ℝ → ℝ} (a : Passage d K γ δ ε C L V η r m U Y)
    (hB : 0 < B) (hC : 0 < C) (hL : 0 < L)
    (hb : 0 < b) (hb' : b ≤ 1/8) (hc : c ≤ 1) (hbc : b ≤ c) (hη : η ≤ 1/2)
    (hv : 0 ≤ V) (hv' : V ≤ B*(c*b))
    (he : r = scale C D L B*√c*b) (hr : r ≤ 1/16)
    (hcub : 2*shockCoeff γ*(b+2*r)^3 ≤ 2*r)
    (hsm : (D+4)*r ≤ 1/16) (hrb : r ≤ b/8) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
    Integrable (U t) (dx 6) ∧
    Clear γ b ((D+1)*(4*L*b^2+V+8*C*(8*b+V)^2)) ((D+4)*r) (Y t) (U t) := by
  have hD := H.lip.1
  obtain ⟨M,A,hE⟩ := a.evolves
  obtain ⟨_,_,est⟩ := anchored_estimates H.gas hk
  refine ⟨((est (by norm_num) (by norm_num) le_rfl (hE.trial 6)).1.2 t
    ⟨ht.1,ht.2.trans (by norm_num)⟩).1,?_⟩
  have hm : mass (a.x.b 0) ≤ 8*b+V := by
    rw [← a.p.walk.initial,a.p.stock]
    exact a.mass_le
  obtain ⟨_,hp,hq⟩ := a.q.budgets hη hD.le hC.le hm
  have hu := (small_error (hb.trans_le hbc) hc hb hbc hC.le hD.le hL.le hB.le hv hv').2.2.2
  have hw : rearCost C (a.x.b 0) a.q.main.val ≤ r := by
    linarith only [he,hq,hu,d.total]
  exact ae_of_all _ fun y => ⟨fun hy => ⟨(a.ahead H t ht y hy.le).1.trans hp,(a.ahead H t ht y hy.le).2.trans hp⟩,
    fun hy hz => a.rear H hη ⟨hb.le,hb'⟩ hr hw hcub hsm hrb t ht y hy hz.le⟩

theorem clear_scale (hg : 1 < γ) (hD : 0 < D) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hl : b ≤ c) (hc : c ≤ 1) (h : 8*shockCoeff γ*b ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hs : (D+4)*R*√c ≤ 1/256) (he : r = R*√c*b) :
    R*√c ≤ 1/256 ∧ r ≤ 1/16 ∧ 2*shockCoeff γ*(b+2*r)^3 ≤ 2*r ∧
    (D+4)*r ≤ 1/16 := by
  have hc' := hb.trans_le hl
  have hz : c ≤ √c := by nlinarith [sq_sqrt hc'.le,sqrt_nonneg c]
  have hR' : 0 < R := by linarith
  have hw : 0 < R*√c := by positivity
  have hu : R*√c ≤ 1/256 := by linarith only [hs,hw,mul_pos hD hw]
  have hv : 0 < r := he.symm ▸ mul_pos hw hb
  have hx : r ≤ b/256 := by linarith only [he,mul_le_mul_of_nonneg_right hu hb.le]
  refine ⟨hu,by linarith only [hx,hb'],?_,?_⟩
  · have hj := (hl.trans hz).trans (le_mul_of_one_le_left (sqrt_nonneg c) hR)
    have hm : b^2 ≤ r := by rw [he,sq]; exact mul_le_mul_of_nonneg_right hj hb.le
    have ha := pow_le_pow_left₀ (by positivity : 0 ≤ b+2*r)
      (by linarith only [hb,hx] : b+2*r ≤ 2*b) 3
    have hk := shockCoeff_pos hg
    linarith only [mul_le_mul_of_nonneg_left ha hk.le,
      mul_le_mul_of_nonneg_right h (sq_nonneg b),hm]
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_right hs hb.le,hb']

theorem pressure_band (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ α R Z J : ℝ, 0 < α ∧ 1 ≤ R ∧ 0 < Z ∧ 0 < J ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (d : TrainData n c b),
    0 < b → b ≤ α → b ≤ c → c ≤ 1 → (D+4)*R*√c ≤ 1/256 →
    Near 1 (reference γ) (c*b) f →
    let g := fun x => New12.train γ b d.w d.z f (x-3)
    let r := R*√c*b
    ∃ (U W : Path) (Y : ℝ → ℝ),
      Admissible γ 4 8 U ∧ TimeLip 4 8 U ∧ SliceEq 4 (U 0) g ∧ New12.TrialBounds γ b Z f U ∧
      Admissible γ 6 8 W ∧ (∀ t ∈ Icc 0 8, SliceEq 4 (U t) (W t)) ∧
      Y 0 = 0 ∧ MainMotion γ b r Y ∧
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
  refine ⟨min α (min (1/8) (1/(8*shockCoeff γ))),R,Z,J,by positivity,h1,hZ,
    by unfold J; positivity,?_⟩

  intro n c b f d hb hb' hbc hc hs hf g r
  obtain ⟨ha,hb₀⟩ := le_min_iff.mp hb'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb₀
  obtain ⟨hr,hr',hcub,hsm⟩ := clear_scale hg hD hb h₁ hbc hc
    ((le_div_iff₀' (by positivity)).mp h₂) h1 hs (rfl : r = _)
  obtain ⟨U,W,Y,F,X,k,hU,hT,hg₀,hbnd,hW,⟨β,hβ⟩,hw,hy,hM,hk',hpass,hx,hlim⟩ :=
    go d hb ha hbc hc hr hf
  refine ⟨U,W,Y,hU,hT,hg₀,hbnd,hW,hw,hy,hM,?_⟩
  intro t ht
  let V := B*initialSize (reference γ) f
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


