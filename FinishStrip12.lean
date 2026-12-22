import Terminal12
import Next.TiltContinue
import Next.TiltSpatial
import Next.BehindTime
import Next.GasVariation

/-!
§6. The Cauchy data in this version of the construction are the three
mollified *outgoing* fields. In particular the pressure coordinate is
logarithm of mollified pressure. No smooth interpolation of the incoming
state followed by a nonlinear shock map is used.
-/
noncomputable section
open Set Real Metric MeasureTheory
open scoped ContDiff
namespace Glass.FinishStrip12
open New12 ForwardGrid

abbrev Coord := (ℝ × ℝ) × ℝ

variable {γ b c t T : ℝ} {n : ℕ} {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n}

def seed (Q V S : CellMeans n) (x : ℝ) : Coord :=
  ((log (middleInterp (press Q) x), middleInterp V x), middleInterp S x)

def gas (γ : ℝ) (a : Coord) := gasState γ a.1.1 a.1.2 a.2

theorem left (Q V S : CellMeans n) (x : ℝ) (hx : x ≤ -1/4) :
    seed Q V S x = ((Q 0,V 0),S 0) := by
  have h : x ≤ (3/4)/(n+1:ℝ) :=
    (hx.trans (by norm_num : (-1:ℝ)/4 ≤ 0)).trans (by positivity)
  simp only [seed,middleInterp_left _ h,press,log_exp]

theorem right (Q V S : CellMeans n) (x : ℝ) (hx : 5/4 ≤ x) :
    seed Q V S x = seed Q V S (5/4) := by
  have h : ((n:ℝ)+1/4)/(n+1:ℝ) ≤ 5/4 := by
    apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  simp only [seed,middleInterp_right _ (h.trans hx),middleInterp_right _ h]

private theorem osc {f : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : eVariationOn f univ ≤ ENNReal.ofReal A) (x y : ℝ) :
    |f x - f y| ≤ A := by
  have he := (eVariationOn.edist_le f (mem_univ x) (mem_univ y)).trans h
  rw [edist_dist,Real.dist_eq] at he
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp he

theorem seed_dist (g : MatchedGrid γ b c u Q V S) (hs : 4*‖adjacent S‖ ≤ 1/4)
    (x y : ℝ) : dist (seed Q V S x) (seed Q V S y) ≤ 16*‖adjacent S‖ := by
  obtain ⟨hp,hv,hS⟩ := g.smooth_variation univ
  let P := middleInterp (press Q)
  have h (z : ℝ) : 1/4 ≤ P z := by
    have h' := osc (by positivity) hp z (-1/4)
    have he : (-1:ℝ)/4 ≤ (3/4)/(n+1:ℝ) :=
      le_trans (by norm_num : (-1:ℝ)/4 ≤ 0) (by positivity)
    rw [middleInterp_left _ he] at h'
    change |P z - exp (Q 0)| ≤ _ at h'
    linarith only [(g.sample 0).band.1,(abs_le.mp h').1,hs]
  have hlog (z w : ℝ) : log (P z) - log (P w) ≤ 16*‖adjacent S‖ := by
    have hz : 0 < P z := (g.smooth_sign z).1
    have hw : 0 < P w := (g.smooth_sign w).1
    have he := add_one_le_exp (log (P z) - log (P w))
    rw [exp_sub,exp_log hz,exp_log hw,le_div_iff₀ hw] at he
    have hp' : P z - P w ≤ 4*‖adjacent S‖ :=
      (le_abs_self _).trans (osc (by positivity) hp z w)
    apply (mul_le_mul_iff_left₀ hw).mp
    linarith only [hp',he,mul_le_mul_of_nonneg_left (h w) (norm_nonneg (adjacent S))]
  simp only [seed,Prod.dist_eq,Real.dist_eq,max_le_iff]
  exact ⟨⟨abs_le.mpr ⟨by linarith only [hlog y x],hlog x y⟩,
      (osc (by positivity) hv x y).trans (by linarith [norm_nonneg (adjacent S)])⟩,
      (osc (norm_nonneg _) hS x y).trans (by linarith [norm_nonneg (adjacent S)])⟩

theorem seed_smooth (g : MatchedGrid γ b c u Q V S) : ContDiff ℝ ∞ (seed Q V S) :=
  (g.smooth_log.prodMk (middleInterp_smooth V)).prodMk (middleInterp_smooth S)

theorem line_bound (g : MatchedGrid γ b c u Q V S) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, deriv (middleInterp V) x ≤ B ∧ |deriv (middleInterp S) x| ≤ B := by
  let F := fun x => triple (seed Q V S x).1.1 (seed Q V S x).1.2 (seed Q V S x).2
  have hf : ContDiff ℝ ∞ F := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact (seed_smooth g).fst.fst
    · exact (seed_smooth g).fst.snd
    · exact (seed_smooth g).snd
  have hl (x : ℝ) (hx : x ≤ -1/4) : F x = F (-1/4) := by
    unfold F
    rw [left _ _ _ x hx,left _ _ _ _ le_rfl]
  have hr (x : ℝ) (hx : 5/4 ≤ x) : F x = F (5/4) := by
    unfold F
    rw [right _ _ _ x hx]
  obtain ⟨M,hM⟩ := tail_deriv_bound hf hl hr
  refine ⟨max M 1,one_pos.trans_le (le_max_right _ _),fun x => ?_⟩
  have hi (i : Fin 3) : |deriv (fun y => F y i) x| ≤ max M 1 := by
    have hd : deriv (fun y => F y i) x = deriv F x i :=
      ((EuclideanSpace.proj i : State →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
        (hf.differentiable (by simp) x).hasDerivAt).deriv
    rw [hd,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (deriv F x) i).trans ((hM x).trans (le_max_left _ _))
  exact ⟨(le_abs_self _).trans (hi 1),hi 2⟩

def d (γ b : ℝ) := 1/chi γ b
def r (γ b : ℝ) := (1-b/64)/chi γ b

def Sol (γ b : ℝ) (Q V S : CellMeans n) (t T : ℝ)
    (q v : Tilt.Plane → ℝ) : Prop :=
  (∀ x, (q (t-d γ b*(x-1),x),v (t-d γ b*(x-1),x)) = (seed Q V S x).1) ∧
  ∀ p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b),
    Tilt.SmoothAt γ q v (middleInterp S) p ∧ ContDiffAt ℝ 1 v (p.2,p.1)

def rangeAt (q v : Tilt.Plane → ℝ) (S : CellMeans n) (p : Tilt.Plane) : Coord :=
  ((q (p.2,p.1),v (p.2,p.1)),middleInterp S p.1)

variable {q v : Tilt.Plane → ℝ}

theorem margin (g : MatchedGrid γ b c u Q V S) (x : ℝ) :
    chi γ b ≤ (1-b/16) * acousticC γ (seed Q V S x).1.1 (middleInterp S x) := by
  have h₁ : 0 < 1-b/16 := by linarith [g.small]
  have h (i) : chi γ b / (1-b/16) ≤ acousticC γ (Q i) (S i) :=
    (div_le_iff₀' h₁).mpr ((g.sample i).gap g.gas g.strength g.small).2
  exact (div_le_iff₀' h₁).mp (interp_sound g.gas Q S x h).2

theorem improve (g : MatchedGrid γ b c u Q V S) {x z : ℝ}
    (hz : (seed Q V S x).1.1 - z ≤ b/32) :
    1/acousticC γ z (middleInterp S x) < (1-b/32)/chi γ b := by
  have hc := acousticC_pos g.gas (seed Q V S x).1.1 (middleInterp S x)
  rw [div_lt_div_iff₀ (acousticC_pos g.gas _ _) (chi_pos g.gas b),one_mul]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (Tilt.sound_ratio g.gas g.strength hz) (by linarith only [g.small]))
  refine (margin g x).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (by nlinarith only [sq_pos_of_pos g.strength]) hc


/-- Speed and oscillation estimates hold on every partial strip.
The variation constant does not depend on the mesh or the horizon. -/
theorem propagation (hg : 1 < γ) {M L : ℝ} (hL : 0 < L) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
    ∀ {n : ℕ} {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n} {b c t T : ℝ}
      {q v : Tilt.Plane → ℝ}, MatchedGrid γ b c u Q V S → b ≤ η →
      (∀ x, ‖seed Q V S x‖ ≤ M) →
      (∀ x y, dist (seed Q V S x) (seed Q V S y) ≤ L*b^6) →
      Sol γ b Q V S t T q v →
      ∀ p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b),
        1/Tilt.sound γ q (middleInterp S) p < (1-b/32)/chi γ b ∧
        dist (rangeAt q v S p) (seed Q V S (-1/4)) ≤ K*b^6 := by
  obtain ⟨m,hm,hgap⟩ := Tilt.gap_floor hg M
  obtain ⟨J,hJ⟩ := Tilt.invariant_lip hg M
  let D := 1 + (J:ℝ)*L
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨η,hη,_,hsmall⟩ := rectangle_small hg hD hm
  let A := 2*D/(alpha γ*(m/2))
  have hα := (alpha_bounds hg).1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨η,max A (2*D)+L,hη,by positivity,?_⟩
  intro n u Q V S b c t T q v g hb hM hosc H
  obtain ⟨hr,hmid,hrd⟩ := ForwardGrid.speed_window hg g.strength g.small
  obtain ⟨hf,hs⟩ := hsmall b g.strength hb
  let a := seed Q V S (-1/4)
  have hSS (x : ℝ) : |middleInterp S x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (seed Q V S x)).trans (hM x)
  have hfloor (p : Tilt.Plane) : m/2+D*b^6 ≤ zGap γ a.1.1 (middleInterp S p.1) := by
    refine hf.trans (hgap _ _ ?_ (hSS p.1))
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le a.1).trans ((norm_fst_le a).trans (hM _))
  have hinit (i : Bool) (p : Tilt.Plane) (heq : t-d γ b*(p.1-1) = p.2) :
      |Tilt.deviation γ a.1.1 a.1.2 q v (middleInterp S) i p| ≤ D*b^6 := by
    have hh := H.1 p.1
    rw [heq] at hh
    unfold Tilt.deviation
    rw [show q (p.2,p.1) = _ from congrArg Prod.fst hh,
      show v (p.2,p.1) = _ from congrArg Prod.snd hh]
    refine (hJ i (seed Q V S p.1).1 a.1 _ ((norm_fst_le _).trans (hM _))
      ((norm_fst_le a).trans (hM _)) (hSS _)).trans ?_
    have hdist : dist (seed Q V S p.1).1 a.1 ≤ L*b^6 :=
      (le_max_left _ (dist (seed Q V S p.1).2 a.2)).trans
        (by rw [← Prod.dist_eq]; exact hosc _ _)
    refine (mul_le_mul_of_nonneg_left hdist J.coe_nonneg).trans ?_
    unfold D
    linarith only [show 0 ≤ b^6 by positivity]
  have hcont : ContinuousOn (fun p => 1/Tilt.sound γ q (middleInterp S) p)
      (Tilt.strip 1 1 t T (d γ b) (r γ b)) := by
    intro p hp
    have hreg := (H.2 p hp).1.2
    exact (Tilt.regular_speed (S := middleInterp S) (q := q) (p := p)
      hg hreg.1 hreg.2 true).continuousAt.continuousWithinAt
  have hstart : ∀ p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b), t-d γ b*(p.1-1) = p.2 →
      1 / Tilt.sound γ q (middleInterp S) p < r γ b := by
    intro p _ heq
    have hh := H.1 p.1
    rw [heq] at hh
    unfold Tilt.sound
    rw [show q (p.2,p.1) = _ from congrArg Prod.fst hh]
    exact lt_trans (g.smooth_sign p.1).2.1 hmid
  have hctrl (U : ℝ) (hU : U ≤ T)
      (hfast : ∀ p ∈ Tilt.strip 1 1 t U (d γ b) (r γ b),
        1/Tilt.sound γ q (middleInterp S) p < r γ b) :
      ∀ p ∈ Tilt.strip 1 1 t U (d γ b) (r γ b),
        1/Tilt.sound γ q (middleInterp S) p < (1-b/32)/chi γ b ∧
        dist (rangeAt q v S p) a ≤ (max A (2*D)+L)*b^6 := by
    intro p hp
    have he (z) (hz : z ∈ Tilt.strip 1 1 t U (d γ b) (r γ b)) :=
      And.intro (H.2 z ⟨hz.1,hz.2.1,hz.2.2.trans (sub_le_sub hU le_rfl)⟩).1.1 (hfast z hz)
    obtain ⟨hv,hq⟩ := Tilt.strip_range (q₀ := a.1.1) (v₀ := a.1.2)
      hg hr hrd (half_pos hm) g.entropy_antitone he
      (fun z _ => hfloor z) (fun i z _ => hinit i z) p hp
    have ht := H.1 p.1
    unfold d at ht
    rw [show q (_,_) = _ from congrArg Prod.fst ht] at hq
    rw [show v (_,_) = _ from congrArg Prod.snd ht] at hv
    refine ⟨improve g ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hq.trans hs)),?_⟩
    rw [add_mul]
    refine (dist_triangle _ (seed Q V S p.1) _).trans (add_le_add ?_ (hosc _ _))
    rw [rangeAt,Prod.dist_eq,show dist (middleInterp S p.1) (seed Q V S p.1).2 = 0 from dist_self _,
      max_eq_left dist_nonneg,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    have hpow : 0 ≤ b^6 := by positivity
    refine ⟨hq.trans ?_,hv.trans ?_⟩
    · rw [← mul_assoc,← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpow
  exact hctrl T le_rfl (Tilt.strip_first hr hrd hmid hcont hstart
    (fun U hU hfast p hp => (hctrl U hU hfast p hp).1))


theorem Sol.slope (H : Sol γ b Q V S t T q v) (g : MatchedGrid γ b c u Q V S) (z : ℝ) :
    |deriv (fun y => exp (q (t-d γ b*(y-1),y))) z| /
        Tilt.sound γ q (middleInterp S) (z,t-d γ b*(z-1))
      ≤ deriv (fun y => v (t-d γ b*(y-1),y)) z := by
  have hq (x : ℝ) : q (t-d γ b*(x-1),x) = log (middleInterp (press Q) x) :=
    congrArg Prod.fst (H.1 x)
  have hv (x : ℝ) : v (t-d γ b*(x-1),x) = middleInterp V x :=
    congrArg Prod.snd (H.1 x)
  have hp (x : ℝ) : exp (q (t-d γ b*(x-1),x)) = middleInterp (press Q) x := by
    rw [hq,exp_log (g.smooth_sign x).1]
  rw [funext hp,funext hv]
  simp only [Tilt.sound,hq]
  exact (g.smooth_sign z).2.2.2

theorem Sol.gradients (H : Sol γ b Q V S t T q v) (g : MatchedGrid γ b c u Q V S)
    {B : ℝ} (hB : 0 < B) (hbound : ∀ x, deriv (middleInterp V) x ≤ B)
    (hgap : ∀ p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b),
       1/Tilt.sound γ q (middleInterp S) p < (1-b/32)/chi γ b) :
    ∀ p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b),
      ∀ i, deriv (fun y => Tilt.Z γ q v (middleInterp S) i (p.1,y)) p.2 ∈
        Icc (-(2*B/(d γ b-r γ b))) 0 := by
  intro p hp
  obtain ⟨hr,hmid,hrd⟩ := ForwardGrid.speed_window g.gas g.strength g.small
  refine (Tilt.direct_bounds (t := t) (T := T) (q := q) (v := v)
    g.gas hr hrd hB.le g.entropy_antitone (fun x hx y hy =>
      ⟨(H.2 (x,y) ⟨hx,hy⟩).1,lt_trans (hgap (x,y) ⟨hx,hy⟩) hmid⟩)
      (fun z _ _ => ⟨H.slope g z,?_⟩) hp.1 hp.2).1
  have hv (x : ℝ) : v (t-d γ b*(x-1),x) = middleInterp V x :=
    congrArg Prod.snd (H.1 x)
  simpa only [← funext hv,d] using hbound z


def base (γ b : ℝ) (Q V S : CellMeans n) (x : ℝ) :=
  stateTilt γ b (seed Q V S x)

theorem gas_smooth (γ : ℝ) : ContDiff ℝ ∞ (gas γ) := by
  have ht : ContDiff ℝ ∞ (fun a : Coord =>
      triple (gasTau γ a.1.1 a.2) a.1.2 (exp a.1.1)) := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact ((contDiff_snd.sub contDiff_fst.fst).div_const γ).exp
    · exact contDiff_fst.snd
    · exact contDiff_fst.fst.exp
  exact (conserved_smooth γ).comp ht

theorem base_smooth (g : MatchedGrid γ b c u Q V S) : ContDiff ℝ ∞ (base γ b Q V S) := by
  have hU := (gas_smooth γ).comp (seed_smooth g)
  have hF := (flux_smooth γ).comp_contDiff hU (fun _ => gasState_physical g.gas _ _ _)
  exact hU.add (contDiff_const (c := 1/chi γ b) |>.smul hF)

theorem gas_speed (hg : 1 < γ) (a : Coord) :
    EulerSound γ (gas γ a) = acousticC γ a.1.1 a.2 := by
  unfold gas
  rw [eulerSound_eq_acoustic hg (gasState_physical hg _ _ _),
    gasState_pressure hg,log_exp,gasState_entropy hg]

/-- Pull the solution back to the physical strip. The clock is shifted
by two only at the end, to use the existing tilted coordinates. -/
theorem lift (hg : 1 < γ)
    {e : OpenPartialHomeomorph State State} (he : ∀ z, e z = gammaFlux γ b z)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hi : ∀ x, e.symm (base γ b Q V S x) = gas γ (seed Q V S x))
    {Y : Tilt.Plane → State} (hy : ∀ x, Y (0,x) = base γ b Q V S x)
    (hz : ∀ w ∈ wedge T (d γ b) (r γ b), Y w ∈ e.target ∧ Tilt.TiltedAt γ e.symm Y w) :
    let U := e.symm ∘ Y ∘ Tilt.shift (d γ b)
    let q := Tilt.logP γ U
    let v := Tilt.vel U
    Sol γ b Q V S 4 T q v ∧
      ∀ p ∈ Tilt.strip 1 1 4 T (d γ b) (r γ b),
        entropy γ (U (p.2,p.1)) = middleInterp S p.1 ∧
        stateTilt γ b (rangeAt q v S p) = Y (Tilt.shift (d γ b) (p.2,p.1)) := by
  intro U q v
  have hu (x : ℝ) : U (4+d γ b*(1-x),x) = gas γ (seed Q V S x) := by
    simp only [U, Function.comp_apply, Tilt.shift,sub_self,hy,hi]
  have hsol (p) (hp : p ∈ Tilt.strip 1 1 4 T (d γ b) (r γ b)) :
      Tilt.SolvesAt γ U p := by
    obtain ⟨hm,hY⟩ := hz _ (in_wedge hp)
    exact Tilt.pull_back hg he hr hm hY
  have hseg (p) (hp : p ∈ Tilt.strip 1 1 4 T (d γ b) (r γ b)) :
      entropy γ (U (p.2,p.1)) = middleInterp S p.1 := by
    have hl : 4+d γ b*(1-p.1) ≤ p.2 := by linarith only [hp.2.1]
    rw [Tilt.entropy_slice hg hl (U := U) (x := p.1) (by
      intro y hY
      exact hsol _ ⟨hp.1,by dsimp; linarith only [hY.1],hY.2.trans hp.2.2⟩),
      hu,gas,gasState_entropy hg]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    unfold q v Tilt.logP Tilt.vel
    rw [show 4-d γ b*(x-1) = 4+d γ b*(1-x) by ring,hu,gas,gasState_pressure hg,log_exp]
    rfl
  · intro p hp
    exact ⟨(hsol p hp).acoustic hg ((middleInterp_smooth S).contDiffAt.of_le (by decide))
      (hseg p hp),(EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffAt.comp _
        (hsol p hp).1⟩
  intro p hp
  refine ⟨hseg p hp,?_⟩
  change gammaFlux γ b (gasState γ (q (p.2,p.1)) (v (p.2,p.1)) (middleInterp S p.1)) = _
  rw [← hseg p hp,show gasState γ (q (p.2,p.1)) (v (p.2,p.1)) (entropy γ (U (p.2,p.1))) =
    U (p.2,p.1) from gasState_surj hg (hsol p hp).2.1, ← he]
  exact e.right_inv (hz _ (in_wedge hp)).1


/- Existence from a uniform a priori estimate for partial strips.
No derivatives of any trial solution are supplied. -/
set_option maxHeartbeats 1200000 in
theorem solve (g : MatchedGrid γ b c u Q V S)
    {e : OpenPartialHomeomorph State State} {ρ : ℝ} (hρ : 0 < ρ)
    (he : ∀ z, e z = gammaFlux γ b z)
    (hreg : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (htgt : closedBall (base γ b Q V S (-1/4)) ρ ⊆ e.target)
    (hi : ∀ x, e.symm (base γ b Q V S x) = gas γ (seed Q V S x))
    (hinit : ∀ x, base γ b Q V S x ∈ closedBall (base γ b Q V S (-1/4)) (ρ/2))
    (hconf : ∀ {T : ℝ} {q v : Tilt.Plane → ℝ}, Sol γ b Q V S 4 T q v →
      ∀ p ∈ Tilt.strip 1 1 4 T (d γ b) (r γ b),
        1/Tilt.sound γ q (middleInterp S) p < (1-b/32)/chi γ b ∧
        stateTilt γ b (rangeAt q v S p) ∈ closedBall (base γ b Q V S (-1/4)) (ρ/2)) :
    ∃ q v, Sol γ b Q V S 4 12 q v := by
  have hg := g.gas
  have hb := g.strength
  let F := base γ b Q V S
  let C := closedBall (F (-1/4)) ρ
  have hstrict : ∀ y ∈ C, TiltStrict γ b e.symm y := by
    apply strict_on_target hg he hreg hρ htgt
    rw [hi,gas_speed hg]
    exact (g.smooth_sign _).2.2.1
  have hl (x : ℝ) (hx : x ≤ -1/4) : F x = F (-1/4) := by
    unfold F base
    rw [left _ _ _ x hx,left _ _ _ _ le_rfl]
  have hr (x : ℝ) (hx : 5/4 ≤ x) : F x = F (5/4) := by
    unfold F base
    rw [right _ _ _ x hx]
  have hstep : local_step γ b (d γ b) (r γ b) ρ e.symm F := by
    refine tilt_restart γ hg b hb g.small e F _ hρ he htgt hreg ?_ (base_smooth g)
      (tail_iterated_deriv_bound (base_smooth g) hl hr) hl hr ?_
    · intro y hy
      exact ⟨hstrict y hy,transformed_smooth hg he (htgt hy)
        (hreg y (htgt hy)).1 (hstrict y hy)⟩
    intro x
    refine ⟨hinit x,?_⟩
    unfold F
    rw [hi,gas_speed hg]
    exact (g.smooth_sign x).2.1
  obtain ⟨hr',_,hrd⟩ := ForwardGrid.speed_window hg hb g.small
  have hmem (T : ℝ) (Y : Tilt.Plane → State)
      (hy : evolves γ (d γ b) (r γ b) T e.symm F Y) :
      ∀ w ∈ wedge T (d γ b) (r γ b), Y w ∈ closedBall (F (-1/4)) (ρ/2) := by
    refine wedge_first hr' hrd hρ (fun z hz =>
      (hy.2 z hz).1.continuousAt.continuousWithinAt) ?_ ?_
    · intro x
      rw [hy.1]
      exact hinit x
    intro t ht hh w hw
    obtain ⟨H,heq⟩ := lift (T := t) (Y := Y) hg he hreg hi hy.1 (fun z hz =>
      ⟨htgt (ball_subset_closedBall (hh z hz)),hy.2 z (wedge_mono ht hz)⟩)
    obtain ⟨p,hp,rfl⟩ := wedge_preimage hw
    change Y (Tilt.shift (d γ b) (p.2,p.1)) ∈ _
    rw [← (heq p hp).2]
    exact (hconf H p hp).2
  have hsol (T : ℝ) (Y : Tilt.Plane → State)
      (hy : evolves γ (d γ b) (r γ b) T e.symm F Y)
      (w) (hw : w ∈ wedge T (d γ b) (r γ b)) :
      Y w ∈ C := closedBall_subset_closedBall (half_le_self hρ.le) (hmem T Y hy w hw)
  obtain ⟨B,hB,hline⟩ := line_bound g
  have hA : 0 < 2*B/(d γ b-r γ b) := div_pos (by positivity) (sub_pos.mpr hrd)
  have hK : IsCompact (e.symm '' C) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono htgt)
  have hP : ∀ z ∈ e.symm '' C, Physical γ z := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hreg y (htgt hy)).1
  obtain ⟨J,hJ,hjac⟩ := jacobian_bound hg b (d γ b) hA hB hK hP
  suffices ∃ Y, evolves γ (d γ b) (r γ b) 12 e.symm F Y by
    obtain ⟨Y,hy⟩ := this
    exact ⟨_,_,(lift (T := 12) (Y := Y) hg he hreg hi hy.1
      (fun z hz => ⟨htgt (hsol _ Y hy z hz),hy.2 z hz⟩)).1⟩
  apply reach_wedge hstep hJ
  intro T hT Y hy w hw
  obtain ⟨H,heq⟩ := lift (T := T) (Y := Y) hg he hreg hi hy.1
    (fun z hz => ⟨htgt (hsol _ Y hy z hz),hy.2 z hz⟩)
  let U := e.symm ∘ Y ∘ Tilt.shift (d γ b)
  have hg' := H.gradients g hB (fun x => (hline x).1) (fun p hp => (hconf H p hp).1)
  refine ⟨hmem T Y hy w hw,?_,?_⟩
  · refine hjac (U := U) (Y := Y) (S := middleInterp S) (T := T) (r := r γ b)
      hT hrd (fun x => (hline x).2)
      (fun z hz => (hy.2 z hz).1.differentiableAt one_ne_zero) ?_ w hw
    intro p hp
    exact ⟨⟨Y (Tilt.shift (d γ b) (p.2,p.1)),hsol _ Y hy _ (in_wedge hp),rfl⟩,
      (heq p hp).1,(H.2 p hp).1.1,hg' p hp,(heq p hp).2⟩
  obtain ⟨p,hp,rfl⟩ := wedge_preimage hw
  have hspeed : EulerSound γ (U (p.2,p.1)) =
      Tilt.sound γ (Tilt.logP γ U) (middleInterp S) p := by
    rw [eulerSound_eq_acoustic hg (show Physical γ (U (p.2,p.1)) from
      (hreg _ (htgt (hsol _ Y hy _ hw))).1)]
    rw [show entropy γ (U (p.2,p.1)) = middleInterp S p.1 from (heq p hp).1]
    rfl
  have hc : 0 < EulerSound γ (U (p.2,p.1)) := by
    rw [hspeed]
    exact acousticC_pos hg _ _
  have hh := (hconf H p hp).1
  exact (exit_speed hg hb hc (by rw [hspeed]; exact hh)).2.2


def center (γ : ℝ) : Coord := ((0,0),entropy γ (reference γ))

/- The smallness assumptions involve only the first sample and the
discrete entropy variation, with constants independent of the mesh. -/
set_option maxHeartbeats 1300000 in
theorem construct (hg : 1 < γ) {R : ℝ} (hR : 0 < R) :
    ∃ δ η K : ℝ, 0 < δ ∧ 0 < η ∧ 0 < K ∧
    ∀ {n : ℕ} {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n} {b c : ℝ},
      MatchedGrid γ b c u Q V S → b ≤ η →
      dist ((Q 0,V 0),S 0) (center γ) ≤ δ → ‖adjacent S‖ ≤ R*b^6 →
      (∃ q v, Sol γ b Q V S 4 12 q v) ∧
      ∀ {t T : ℝ} {q v : Tilt.Plane → ℝ}, Sol γ b Q V S t T q v →
        ∀ p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b),
          1/Tilt.sound γ q (middleInterp S) p < (1-b/32)/chi γ b ∧
          dist (rangeAt q v S p) ((Q 0,V 0),S 0) ≤ K*b^6 := by
  have hphys : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,K₀,a,κ,hρ,_,ha,hκ,hchart⟩ := gammaFlux_ball hg hphys
  let M := ‖center γ‖ + 2
  have he : gas γ (center γ) = reference γ := by
    have hp : pressure γ (reference γ) = 1 :=
      pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
    have hh := gasState_surj hg hphys
    rw [hp,log_one] at hh
    exact hh
  obtain ⟨J,hJ⟩ := (gas_smooth γ).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : Coord) M) (isCompact_closedBall _ _)
  let G := (J:ℝ)+1
  have hG : 0 < G := by unfold G; positivity
  have hgl (x y : Coord) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
      dist (gas γ x) (gas γ y) ≤ G * dist x y :=
    (hJ.dist_le_mul _ (mem_closedBall_zero_iff.mpr hx) _ (mem_closedBall_zero_iff.mpr hy)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  let L := 16*R
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨η,K,hη,hK,hprop⟩ := propagation (M := M) hg hL
  obtain ⟨F,hF,hfl⟩ := stateTilt_lip hg (M+K)
  obtain ⟨μ,hμ,hscale⟩ := tilt_scale ha (half_pos hκ)
    (show 0 < max (G*L) (F*(L+K)) by positivity)
  refine ⟨min 1 (ρ/G),min η (min μ (1/L)),K,by positivity,by positivity,hK,?_⟩
  intro n u Q V S b c g hb hcenter hTV
  obtain ⟨hη',hμ',hsmall⟩ := show b ≤ η ∧ b ≤ μ ∧ b ≤ 1/L by
    simpa only [le_min_iff] using hb
  have hb₀ := g.strength
  have hb₁ : b ≤ 1 := by linarith only [g.small]
  have hpow : b^6 ≤ b := pow_le_of_le_one hb₀.le hb₁ (by decide)
  have hp : 0 ≤ b^6 := by positivity
  have hsm := (mul_le_mul_of_nonneg_left hpow hL.le).trans ((le_div_iff₀' hL).mp hsmall)
  have hTV' : 4*‖adjacent S‖ ≤ 1/4 := by unfold L at hsm; linarith only [hTV,hsm]
  have hosc (x y : ℝ) : dist (seed Q V S x) (seed Q V S y) ≤ L*b^6 := by
    refine (seed_dist g hTV' x y).trans ?_
    unfold L
    linarith only [hTV]
  let z := seed Q V S (-1/4)
  have hz : z = ((Q 0,V 0),S 0) := left _ _ _ _ le_rfl
  rw [← hz] at hcenter
  have hc : ‖z‖ ≤ ‖center γ‖+1 := by
    have hh := (le_min_iff.mp hcenter).1
    rw [dist_eq_norm_sub] at hh
    exact (norm_le_norm_sub_add z (center γ)).trans (by linarith only [hh])
  have hM (x : ℝ) : ‖seed Q V S x‖ ≤ M := by
    have hh : dist (seed Q V S x) z ≤ 1 := (hosc x _).trans hsm
    rw [dist_eq_norm_sub] at hh
    unfold M
    exact (norm_le_norm_sub_add _ z).trans (by linarith only [hh,hc])
  have hnear : gas γ z ∈ closedBall (reference γ) ρ := by
    rw [mem_closedBall,← he]
    exact (hgl z _ (hM _) (by unfold M; linarith)).trans
      ((le_div_iff₀' hG).mp (le_min_iff.mp hcenter).2)
  have hgap : 1/EulerSound γ (gas γ z) < (1-b/32)/chi γ b := by
    rw [gas_speed hg]
    exact (g.smooth_sign _).2.1
  obtain ⟨e,heq,hsrc,htgt,hreg⟩ := hchart hnear hb₀ hb₁ hgap
  obtain ⟨hlo,hhi⟩ := hscale b hb₀ hb₁ hμ'
  have hreach (x : Coord) (hx : dist x z ≤ (L+K)*b^6) (hm : ‖x‖ ≤ M+K) :
      stateTilt γ b x ∈ closedBall (base γ b Q V S (-1/4)) (κ*b^2/2) := by
    rw [mem_closedBall,← div_mul_eq_mul_div]
    refine (hfl b ⟨hb₀.le,hb₁⟩ x z hm ((hM _).trans (le_add_of_nonneg_right hK.le))).trans ?_
    refine (mul_le_mul_of_nonneg_left hx hF.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hp).trans hhi
  have hsol := fun {t T q v} (H : Sol γ b Q V S t T q v) => hprop g hη' hM hosc H
  refine ⟨?_,?_⟩
  · refine solve g (by positivity : 0 < κ*b^2) heq
      (fun y hy => ⟨(hreg y hy).1,(hreg y hy).2.1⟩) htgt ?_ ?_ ?_
    · intro x
      have hx : gas γ (seed Q V S x) ∈ e.source := by
        rw [hsrc,mem_ball]
        refine (hgl _ z (hM x) (hM _)).trans_lt ?_
        refine (mul_le_mul_of_nonneg_left (hosc x _) hG.le).trans_lt ?_
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hp).trans_lt hlo
      change e.symm (gammaFlux γ b (gas γ (seed Q V S x))) = _
      rw [← heq]
      exact e.left_inv hx
    · intro x
      exact hreach _ ((hosc x _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) hp))
        ((hM x).trans (le_add_of_nonneg_right hK.le))
    intro T q v H p h
    obtain ⟨hfast,hx⟩ := hsol H p h
    refine ⟨hfast,hreach _ (hx.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) hp)) ?_⟩
    rw [dist_eq_norm_sub] at hx
    exact (norm_le_norm_sub_add _ z).trans (by
      unfold z
      linarith only [hx,hM (-1/4),mul_le_of_le_one_right hK.le (hpow.trans hb₁)])
  intro t T q v H p hp'
  rw [← hz]
  exact hsol H p hp'


def delay (q : Tilt.Plane → ℝ) (p : Tilt.Plane) := q (p.1-2,p.2)

/-- The physical time coordinate is restored before taking any trace. -/
theorem Sol.shift (H : Sol γ b Q V S 4 12 q v) :
    Sol γ b Q V S 6 14 (delay q) (delay v) := by
  constructor
  · intro x
    simp only [delay,show 6-d γ b*(x-1)-2 = 4-d γ b*(x-1) by ring]
    exact H.1 x
  rintro ⟨x,s⟩ hp
  have hm : (x,s-2) ∈ Tilt.strip 1 1 4 12 (d γ b) (r γ b) := by
    refine ⟨hp.1,?_,?_⟩ <;> dsimp <;> linarith only [hp.2.1,hp.2.2]
  obtain ⟨⟨⟨_,_,hs,hp',hv'⟩,hq,hS⟩,hv⟩ := H.2 _ hm
  have hd : ContDiffAt ℝ 1 (fun p : Tilt.Plane => (p.1-2,p.2)) (s,x) := by fun_prop
  have hq' : ContDiffAt ℝ 1 (delay q) (s,x) := hq.comp (f := fun p : Tilt.Plane => (p.1-2,p.2)) (s,x) hd
  have hv'' : ContDiffAt ℝ 1 (delay v) (s,x) := hv.comp (f := fun p : Tilt.Plane => (p.1-2,p.2)) (s,x) hd
  refine ⟨⟨⟨hq'.differentiableAt_one,hv''.differentiableAt_one,hs,?_,?_⟩,hq',hS⟩,hv''⟩
  · simp only [delay,deriv_comp_sub_const (f := fun a => v (a,x))]
    exact hp'
  · simp only [delay,deriv_comp_sub_const (f := fun a => exp (q (a,x)))]
    exact hv'

def field (γ : ℝ) (q v : Tilt.Plane → ℝ) (S : CellMeans n) (s : ℝ) : Profile :=
  fun x => gasState γ (q (s,x)) (v (s,x)) (middleInterp S x)

theorem Sol.euler (H : Sol γ b Q V S t T q v) (hg : 1 < γ)
    (p) (hp : p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b)) :
    Tilt.SolvesAt γ (fun z => field γ q v S z.1 z.2) p ∧
      entropy γ (field γ q v S p.2 p.1) = middleInterp S p.1 := by
  obtain ⟨⟨ha,hq,hS⟩,hv⟩ := H.2 p hp
  exact ⟨ha.solves (p := (p.2,p.1)) hg hq hv hS,gasState_entropy hg _ _ _⟩

def Fast (γ b : ℝ) (S : CellMeans n) (t T : ℝ) (q : Tilt.Plane → ℝ) :=
  ∀ p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b),
    1/Tilt.sound γ q (middleInterp S) p < (1-b/32)/chi γ b

theorem Sol.stationary (H : Sol γ b Q V S 6 14 q v) (g : MatchedGrid γ b c u Q V S)
    (hf : Fast γ b S 6 14 q) :
    SliceEq 1 (field γ q v S 12) (fun x => gasState γ (Q 0) (V 0) (middleInterp S x)) ∧
      StationaryTrace γ (field γ q v S 12) := by
  obtain ⟨hr,hmid,hrd⟩ := ForwardGrid.speed_window g.gas g.strength g.small
  have hd := inv_chi_le g.gas g.strength
  let A := 6+d γ b*(1+1/4)
  let B := 12+r γ b*(1+1/4)
  have he (y : ℝ) : A-d γ b*(y-(-1/4)) = 6-d γ b*(y-1) := by unfold A; ring
  have hfan : Tilt.fan (-1/4) 1 A B (d γ b) (r γ b) ⊆
      Tilt.strip 1 1 6 14 (d γ b) (r γ b) := by
    rintro p ⟨hx,hlo,_,hhi⟩
    rw [he] at hlo
    unfold B at hhi
    exact ⟨hx,hlo,by linarith only [hhi]⟩
  have hleft (y : ℝ) (hy : y ≤ -1/4) :
      q (A-d γ b*(y-(-1/4)),y) = Q 0 ∧ v (A-d γ b*(y-(-1/4)),y) = V 0 := by
    rw [he]
    have h := H.1 y
    rw [left _ _ _ y hy] at h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have hconst := Tilt.propagate (d := d γ b) (r := r γ b) (T := B)
    g.gas hr (hrd.le.trans hd) hrd g.entropy_antitone
    (fun p hp => (H.2 p (hfan hp)).1.1)
    (fun p hp => (hf p (hfan hp)).trans hmid) hleft
  have hs : SliceEq 1 (field γ q v S 12)
      (fun x => gasState γ (Q 0) (V 0) (middleInterp S x)) := by
    unfold SliceEq dx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hm : (x,12) ∈ Tilt.fan (-1/4) 1 A B (d γ b) (r γ b) := by
      have hm₁ : 0 ≤ d γ b*x := mul_nonneg (hr.trans hrd).le hx.1.le
      have hm₂ : 0 ≤ r γ b*(1-x) := mul_nonneg hr.le (sub_nonneg.mpr hx.2.le)
      have hd' : d γ b ≤ 1 := hd
      refine ⟨hx.2.le,?_,?_,?_⟩ <;> dsimp [A,B] <;> linarith only [hm₁,hm₂,hd',hx.2]
    obtain ⟨h₁,h₂⟩ := hconst (x,12) hm
    simp [field,h₁,h₂]
  refine ⟨hs,exp (Q 0),V 0,?_⟩
  filter_upwards [hs] with x hx
  rw [hx]
  exact ⟨gasState_pressure g.gas _ _ _,by simp [gasState,conserved,triple]⟩


/-- The portion of the physical strip swept out by the postshock solution
over a common horizontal interval. -/
theorem inside (g : MatchedGrid γ b c u Q V S) {l x s : ℝ} (hl : l ≤ x) (hx : x ≤ 1)
    (hs : 6+d γ b*(1-l) ≤ s) (hs' : s ≤ 12) :
    (x,s) ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b) := by
  obtain ⟨hr,_,hrd⟩ := ForwardGrid.speed_window g.gas g.strength g.small
  refine ⟨hx,?_,?_⟩ <;> dsimp
  · linarith only [hs,mul_le_mul_of_nonneg_left hl (show 0 ≤ d γ b from (hr.trans hrd).le)]
  · linarith only [hs',mul_nonneg (show 0 ≤ r γ b from hr.le) (sub_nonneg.mpr hx)]

theorem Sol.sign (H : Sol γ b Q V S t T q v) (g : MatchedGrid γ b c u Q V S)
    (hf : Fast γ b S t T q) (p) (hp : p ∈ Tilt.strip 1 1 t T (d γ b) (r γ b)) :
    1 ≤ Tilt.sound γ q (middleInterp S) p ∧
      Tilt.sound γ q (middleInterp S) p * |deriv (fun y => v (p.2,y)) p.1| ≤
        deriv (fun y => exp (q (p.2,y))) p.1 := by
  obtain ⟨hr,hmid,hrd⟩ := ForwardGrid.speed_window g.gas g.strength g.small
  have hd := inv_chi_le g.gas g.strength
  have hc : 0 < Tilt.sound γ q (middleInterp S) p := acousticC_pos g.gas _ _
  constructor
  · simpa using ((div_lt_iff₀ hc).mp
      ((hf p hp).trans_le (hmid.le.trans (hrd.le.trans hd)))).le
  exact Tilt.pressure_sign (t := t) (T := T) (a := 1) (b := 1) (q := q) (v := v)
    g.gas hr hrd g.entropy_antitone (fun x hx y hy =>
      ⟨(H.2 (x,y) ⟨hx,hy⟩).1,(hf (x,y) ⟨hx,hy⟩).trans hmid⟩)
    (fun z _ _ => H.slope g z) hp.1 hp.2

theorem Sol.variation (H : Sol γ b Q V S 6 14 q v) (g : MatchedGrid γ b c u Q V S)
    (hf : Fast γ b S 6 14 q) {l k s : ℝ} (hl : l ≤ k) (hk : k ≤ 1)
    (hs : 6+d γ b*(1-l) ≤ s) (hs' : s ≤ 12) :
    let P := fun y => exp (q (s,y))
    MonotoneOn P (Icc l k) ∧
      eVariationOn (fun y => v (s,y)) (Icc l k) ≤ ENNReal.ofReal (P k - P l) ∧
      eVariationOn P (Icc l k) ≤ ENNReal.ofReal (P k - P l) := by
  obtain ⟨hr,hmid,hrd⟩ := ForwardGrid.speed_window g.gas g.strength g.small
  exact Tilt.spatial_variation (t := 6) (T := 14) (a := 1) (b := 1) (q := q) (v := v)
    g.gas hr hrd g.entropy_antitone (fun x hx y hy =>
      ⟨(H.2 (x,y) ⟨hx,hy⟩).1,(hf (x,y) ⟨hx,hy⟩).trans hmid⟩)
    (fun z _ _ => H.slope g z) (hrd.le.trans (inv_chi_le g.gas g.strength)) hl hk
    (fun x hx => (inside g hx.1 (hx.2.trans hk) hs hs').2)

structure Finished (γ b C : ℝ) (Q V S : CellMeans n) (q v : Tilt.Plane → ℝ) : Prop where
  solution : Sol γ b Q V S 6 14 q v
  fast : Fast γ b S 6 14 q
  terminal : SliceEq 1 (field γ q v S 12)
    (fun x => gasState γ (Q 0) (V 0) (middleInterp S x)) ∧ StationaryTrace γ (field γ q v S 12)
  amplitude : ∀ p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b),
    dist (rangeAt q v S p) ((Q 0,V 0),S 0) ≤ C*b^6
  spatial : ∀ {l k s : ℝ}, l ≤ k → k ≤ 1 → 6+d γ b*(1-l) ≤ s → s ≤ 12 →
    let P := fun x => exp (q (s,x))
    P k-P l ≤ C*b^6 ∧ eVariationOn (field γ q v S s) (Icc l k) ≤ ENNReal.ofReal (C*b^6)
  temporal : ∀ {l k s t : ℝ}, l ≤ k → k ≤ 1 → 6+d γ b*(1-l) ≤ s → s ≤ t → t ≤ 12 →
    (∫ x in Icc l k, ‖field γ q v S t x - field γ q v S s x‖) ≤ C*b^6*(t-s)


set_option maxHeartbeats 1300000 in
/-- The complete postshock construction. The same constant controls the
amplitude, the horizontal BV estimate and the time estimate on rectangles.
The slope bound is available as Sol.sign and the pressure and velocity TV
bounds as Sol.variation. -/
theorem finish (hg : 1 < γ) {R : ℝ} (hR : 0 < R) :
    ∃ δ η C : ℝ, 0 < δ ∧ 0 < η ∧ 0 < C ∧
    ∀ {n : ℕ} {u : Fin (n+1) → ℝ × ℝ} {Q V S : CellMeans n} {b c : ℝ},
      MatchedGrid γ b c u Q V S → b ≤ η →
      dist ((Q 0,V 0),S 0) (center γ) ≤ δ → ‖adjacent S‖ ≤ R*b^6 →
      ∃ q v, Finished γ b C Q V S q v := by
  obtain ⟨δ,η,K,hδ,hη,hK,hconst⟩ := construct hg hR
  let A := K + (δ + ‖center γ‖)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨J,hJ,hgas⟩ := gas_variation γ A hA.le
  let P := exp A * (2*K)
  have hP : 0 < P := by unfold P; positivity
  let M := 2+A+exp A
  have hM : 0 < M := by unfold M; positivity
  let C := max K (max P (max (J*(P+P+R)) (M*P)))
  refine ⟨δ,η,C,hδ,hη,hK.trans_le (le_max_left _ _),?_⟩
  intro n u Q V S b c g hb hc hS
  obtain ⟨⟨q₀,v₀,H₀⟩,hprop⟩ := hconst g hb hc hS
  let q := delay q₀
  let v := delay v₀
  have H : Sol γ b Q V S 6 14 q v := H₀.shift
  have hf : Fast γ b S 6 14 q := fun p hp => (hprop H p hp).1
  have hpow : 0 ≤ b^6 := by positivity
  have hpow' : b^6 ≤ 1 := pow_le_one₀ g.strength.le (by linarith only [g.small])
  have ha : ‖((Q 0,V 0),S 0)‖ ≤ δ + ‖center γ‖ := by
    rw [dist_eq_norm_sub] at hc
    exact (norm_le_norm_sub_add _ (center γ)).trans (add_le_add hc le_rfl)
  have hbox (p) (hp : p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b)) :
      |q (p.2,p.1)| ≤ A ∧ |v (p.2,p.1)| ≤ A ∧ |middleInterp S p.1| ≤ A := by
    have hx := (hprop H p hp).2.trans (mul_le_of_le_one_right hK.le hpow')
    rw [dist_eq_norm_sub] at hx
    have hh : ‖rangeAt q v S p‖ ≤ A :=
      (norm_le_norm_sub_add _ _).trans (add_le_add hx ha)
    simpa only [rangeAt,Prod.norm_def,Real.norm_eq_abs,max_le_iff,and_assoc] using hh
  have hpress {l k s : ℝ} (hl : l ≤ k) (hk : k ≤ 1)
      (hs : 6+d γ b*(1-l) ≤ s) (hs' : s ≤ 12) :
      exp (q (s,k))-exp (q (s,l)) ≤ P*b^6 := by
    have hm := inside g hl hk hs hs'
    have hn := inside g le_rfl (hl.trans hk) hs hs'
    have hdist : dist (rangeAt q v S (k,s)) (rangeAt q v S (l,s)) ≤ 2*K*b^6 := by
      refine (dist_triangle_right _ _ ((Q 0,V 0),S 0)).trans ?_
      linarith only [(hprop H _ hm).2,(hprop H _ hn).2]
    simp only [rangeAt,Prod.dist_eq,Real.dist_eq,max_le_iff] at hdist
    have hq : q (s,k)-q (s,l) ≤ 2*K*b^6 := (le_abs_self _).trans hdist.1.1
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q (s,l) - q (s,k)))
      (exp_pos (q (s,k))).le
    rw [← exp_add,add_sub_cancel] at he
    have he' : exp (q (s,k)) ≤ exp A := exp_le_exp.mpr
      ((le_abs_self _).trans (hbox _ hm).1)
    have hx := (mul_le_mul_of_nonneg_left hq (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right he' (by positivity))
    unfold P
    linarith only [he,hx]
  obtain ⟨h₁,h₂,h₃,h₄⟩ : K ≤ C ∧ P ≤ C ∧ J*(P+P+R) ≤ C ∧ M*P ≤ C := by
    exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨q,v,H,hf,H.stationary g hf,fun p hp =>
    (hprop H p hp).2.trans (mul_le_mul_of_nonneg_right h₁ hpow),?_,?_⟩
  · intro l k s hl hk hs hs'
    have h := hpress hl hk hs hs'
    refine ⟨h.trans (mul_le_mul_of_nonneg_right h₂ hpow),?_⟩
    obtain ⟨_,hv,hp⟩ := H.variation g hf hl hk hs hs'
    have he := ENNReal.ofReal_le_ofReal h
    refine (hgas (fun x => q (s,x)) (fun x => v (s,x)) (middleInterp S)
      (Icc l k) (P*b^6) (P*b^6) (R*b^6) (by positivity) (by positivity) (by positivity)
      (fun x hx => hbox _ (inside g hx.1 (hx.2.trans hk) hs hs')) (hp.trans he) (hv.trans he)
      ((g.smooth_variation _).2.2.trans (ENNReal.ofReal_le_ofReal hS))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_le_mul_of_nonneg_right h₃ hpow]
  intro l k s t hl hk hs hst ht
  refine (Tilt.behind_time (q := q) (v := v) (S := middleInterp S) (D := P*b^6)
    hg hl hst hM.le ?_ (fun y hy => hpress hl hk (hs.trans hy.1) (hy.2.trans ht))).trans ?_
  · intro y hy x hx
    have hm := inside g hx.1 (hx.2.trans hk) (hs.trans hy.1) (hy.2.trans ht)
    obtain ⟨hc',hd⟩ := H.sign g hf _ hm
    obtain ⟨hq,hv,_⟩ := hbox _ hm
    exact ⟨(H.2 _ hm).1,(H.2 _ hm).2,(le_mul_of_one_le_left (abs_nonneg _) hc').trans hd,
      add_le_add (add_le_add le_rfl hv) (exp_le_exp.mpr ((le_abs_self _).trans hq))⟩
  rw [← mul_assoc M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hpow) (sub_nonneg.mpr hst)

end Glass.FinishStrip12


