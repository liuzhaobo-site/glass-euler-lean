import FinishStrip12
import Trains12

/-!
From the incoming trace in §6 to the outgoing strip. No unproved
choice of incident strengths or smooth solution occurs in the hypotheses.
Rankine–Hugoniot is asserted at samples and on their flat middle halves,
not in the smoothing gaps.
-/
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Glass.IncidentStrip12
open New12 New12.Trains FinishStrip12

variable {γ b c R C D : ℝ} {n j : ℕ} {f : Profile}

def pairs (n : ℕ) (γ : ℝ) (f : Profile) := midSamples n (incoming γ f)
def ent (n : ℕ) (γ : ℝ) (f : Profile) := midSamples n (sal γ f)
def strength (n : ℕ) (γ b : ℝ) (f : Profile) : CellMeans n :=
  fun i => drive γ b (pairs n γ f i).1 (ent n γ f i)
def Q (n : ℕ) (γ b : ℝ) (f : Profile) : CellMeans n :=
  fun i => (pairs n γ f i).1 + strength n γ b f i
def V (n : ℕ) (γ b : ℝ) (f : Profile) : CellMeans n :=
  fun i => (pairs n γ f i).2 - (exp (Q n γ b f i) - exp (pairs n γ f i).1)/chi γ b
def S (n : ℕ) (γ b : ℝ) (f : Profile) := output γ b (pairs n γ f) (ent n γ f)
def prior (n : ℕ) (γ : ℝ) (f : Profile) (i : Fin (n+1)) :=
  gasState γ (pairs n γ f i).1 (pairs n γ f i).2 (ent n γ f i)

structure Small (n : ℕ) (γ b : ℝ) (f : Profile) : Prop where
  pair : ∀ i, ‖pairs n γ f i‖ ≤ b
  entropy : ∀ i, |ent n γ f i - entropy γ (reference γ)| ≤ b
  speed : ∀ i, |log (acousticC γ (pairs n γ f i).1 (ent n γ f i))| ≤ b/8

theorem small (hg : 1 < γ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {n : ℕ} {b c : ℝ} {f : Profile}, 0 < n → 0 < b → b ≤ 1 → 0 < c → c ≤ ε →
      Near 1 (reference γ) (c*b) f → Small n γ b f := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ε,A,hε,hA,H⟩ := initial_coordinates hg hp
  obtain ⟨δ,B,hδ,hB,hs⟩ := speed_test hg
  refine ⟨min ε (min δ (min (1/A) (1/(16*B)))),by positivity,?_⟩
  intro n b c f hn hb hb' hc hc' hf
  obtain ⟨ha,hd,ha',hd'⟩ : c ≤ ε ∧ c ≤ δ ∧ c ≤ 1/A ∧ c ≤ 1/(16*B) := by
    simpa only [le_min_iff] using hc'
  have h₀ := mul_le_of_le_one_right hc.le hb'
  have hN : 2 ≤ n+1 := by omega
  obtain ⟨g,he,_,_,hq,hv,hS⟩ := H (mul_pos hc hb) (h₀.trans ha) hf
  have h₁ : A*(c*b) ≤ b := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hb.le ((le_div_iff₀' hA).mp ha')
  have hm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (F : State → X) (i : Fin (n+1)) :
      midSamples n (F ∘ f) i = midSamples n (F ∘ g) i := by
    unfold midSamples midMean
    congr 1
    apply integral_congr_ae
    have hfg : f =ᵐ[volume.restrict (midCell (n+1) i.val)] g :=
      ae_mono (Measure.restrict_mono_set volume (midCell_subset hN i.isLt)) he
    filter_upwards [hfg] with x hx using congrArg F hx
  have hp₀ : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  constructor
  · intro i
    rw [show pairs n γ f i = pairs n γ g i from hm (fun z => (log (pressure γ z),z 1)) i]
    refine (midMean_norm_bound hN i.isLt (f := incoming γ g) (fun x hx => ?_)).trans h₁
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by simpa [incoming,hp₀] using hq.1 x hx)
      (by simpa only [incoming,show reference γ 1 = 0 from rfl,sub_zero] using hv.1 x hx)
  · intro i
    rw [show ent n γ f i = ent n γ g i from hm (entropy γ) i,← Real.norm_eq_abs]
    exact (midMean_dist_bound hN i.isLt (f := sal γ g) (hS.2.trans_lt ENNReal.ofReal_lt_top).ne
      (fun x hx => by simpa [sal] using hS.1 x hx)).trans h₁
  intro i
  refine (hs hn (mul_pos hc hb) (h₀.trans hd) hf i).2.trans ?_
  linarith only [mul_le_mul_of_nonneg_right
    ((le_div_iff₀' (show 0 < 16*B by positivity)).mp hd') hb.le]

theorem Small.drive (h : Small n γ b f) (hg : 1 < γ) (hb : 0 < b) (i : Fin (n+1)) :
    strength n γ b f i ∈ Icc (b/2) (2*b) ∧
      acousticC γ (pairs n γ f i).1 (ent n γ f i) * chi γ (strength n γ b f i) = chi γ b :=
  ⟨(drive_spec hg hb (h.speed i)).1,(drive_spec hg hb (h.speed i)).2.1⟩

theorem Small.grid (h : Small n γ b f) (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hc : 0 < c) (hc' : c ≤ beta γ/512)
    (he : ∀ i, ‖meanJumps (pairs n γ f) i‖/(c*b) ≤ -adjacent (S n γ b f) i) :
    MatchedGrid γ b c (pairs n γ f) (Q n γ b f) (V n γ b f) (S n γ b f) := by
  refine MatchedGrid.of_incident hg hb hb' hc hc' (pairs n γ f) (ent n γ f) (strength n γ b f)
    (fun i => ?_) (fun i => (h.drive hg hb i).1) (fun i => (h.drive hg hb i).2) he
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le _).trans ((h.pair i).trans (by linarith))

def gain (γ : ℝ) := 16*shockCoeff γ/3

theorem Small.increase (h : Small n γ b f) (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/8)
    (i : Fin (n+1)) :
    0 < S n γ b f i - ent n γ f i ∧ S n γ b f i - ent n γ f i ≤ gain γ*b^3 := by
  have hi := (h.drive hg hb i).1
  have hp := (half_pos hb).trans_le hi.1
  change 0 < ent n γ f i + jump γ (strength n γ b f i) - ent n γ f i ∧
    ent n γ f i + jump γ (strength n γ b f i) - ent n γ f i ≤ _
  rw [add_sub_cancel_left]
  refine ⟨jump_pos hg hp,(jump_bounds hg hp (by linarith only [hi.2,hb'])).2.trans ?_⟩
  have := shockCoeff_pos hg
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hi.2 3)
    (show 0 ≤ 2*shockCoeff γ/3 by positivity)).trans_eq (by unfold gain; ring)


def factor (γ : ℝ) := 5+gain γ

theorem Small.first (h : Small n γ b f) (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/8)
    (g : MatchedGrid γ b c (pairs n γ f) (Q n γ b f) (V n γ b f) (S n γ b f))
    (i : Fin (n+1)) :
    dist ((Q n γ b f i,V n γ b f i),S n γ b f i) (FinishStrip12.center γ) ≤ factor γ*b := by
  have hpair := h.pair i
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hpair
  have hq := (g.sample i).strength
  have hq₀ : (pairs n γ f i).1 ≤ Q n γ b f i := by linarith only [hb,hq.1]
  have hu := (g.sample i).band.2
  have hχ := chi_pos hg b
  have hΔ : exp (Q n γ b f i) - exp (pairs n γ f i).1 ≤ 4*b := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp ((pairs n γ f i).1-Q n γ b f i))
      (exp_pos (Q n γ b f i)).le
    rw [← exp_add,add_sub_cancel] at he
    linarith only [he,mul_le_mul hq.2 hu (exp_pos _).le (show 0 ≤ 2*b by positivity)]
  have hl : 0 ≤ exp (Q n γ b f i) - exp (pairs n γ f i).1 :=
    sub_nonneg.mpr (exp_le_exp.mpr hq₀)
  have hd : (exp (Q n γ b f i)-exp (pairs n γ f i).1)/chi γ b ∈ Icc 0 (4*b) := by
    refine ⟨div_nonneg hl hχ.le,?_⟩
    rw [div_eq_mul_one_div]
    exact (mul_le_of_le_one_right hl (inv_chi_le hg hb)).trans hΔ
  have hG : 0 < gain γ := by have := shockCoeff_pos hg; unfold gain; positivity
  have hG' := mul_pos hG hb
  have hj := h.increase hg hb hb' i
  have hsmall := mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hb.le (show b ≤ 1 by linarith) (by decide : 3 ≠ 0)) hG.le
  simp only [FinishStrip12.center,Prod.dist_eq,Real.dist_eq,sub_zero,max_le_iff,factor]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp hpair.1,hq.1,hq.2,hG',hb]
  · rw [(g.sample i).momentum,abs_le]
    constructor <;> linarith only [abs_le.mp hpair.2,hd.1,hd.2,hG',hb]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h.entropy i),hj.1,hj.2,hsmall,hG',hb]

variable {q v : Tilt.Plane → ℝ}

theorem sample_rh (h : Small n γ b f) (hg : 1 < γ) (hb : 0 < b)
    (H : Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v)
    (i : Fin (n+1)) {x : ℝ} (hx : x ∈ midCell (n+1) i.val) :
    let U := prior n γ f i
    let W := field γ q v (S n γ b f) (6+(1-x)/chi γ b) x
    normalFlux γ b W = normalFlux γ b U ∧
      0 < chi γ b * (entropy γ W - entropy γ U) := by
  intro U W
  have hm : x ∈ Icc (((i.val:ℝ)+1/4)/(n+1:ℝ)) (((i.val:ℝ)+3/4)/(n+1:ℝ)) := by
    simpa only [midCell,Nat.cast_add,Nat.cast_one] using Ioo_subset_Icc_self hx
  have ht := H.solution.1 x
  rw [show 6-d γ b*(x-1) = 6+(1-x)/chi γ b by unfold d; ring,
      seed,middleInterp_middle _ i hm,middleInterp_middle _ i hm,press,log_exp] at ht
  obtain ⟨hd,hs⟩ := h.drive hg hb i
  have hf := (incidentEntropy_iff hg b (pairs n γ f i).1 (S n γ b f i)
    (strength n γ b f i) (ent n γ f i)).mp ⟨hs,rfl⟩
  have hi : U = incidentState hg b (pairs n γ f i) (S n γ b f i) := by
    rw [incidentState,← hf.2]
    rfl
  have hw : W = transmittedState hg b (pairs n γ f i) (S n γ b f i) := by
    unfold W field
    rw [show q (_,_) = _ from congrArg Prod.fst ht,show v (_,_) = _ from congrArg Prod.snd ht,
      middleInterp_middle _ i hm,transmittedState,fixedVelocity,fixedLogP,← hf.1]
    rfl
  rw [hw,hi]
  exact ⟨normal_fixed hg _ _ _,fixed_production hg _ _ _ (hf.1 ▸ (half_pos hb).trans_le hd.1)⟩

theorem sampled (hg : 1 < γ) (hn : 0 < n)
    (H : Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v) :
    midSamples n (entropy γ ∘ field γ q v (S n γ b f) 12) = S n γ b f :=
  (gas_samples hg hn H.terminal.1).2.trans (smoothed_means hn _)


/-- Entry point using just the actual incoming trace and the two
conclusions of (6.8). -/
theorem from_trace (hg : 1 < γ) (hR : 0 < R) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile}, 0 < n → 0 < b → b ≤ c → 0 < c → c ≤ ε →
      Near 1 (reference γ) (c*b) f →
      ‖adjacent (S n γ b f)‖ ≤ R*b^6 →
      (∀ i, ‖meanJumps (pairs n γ f) i‖/(c*b) ≤ -adjacent (S n γ b f) i) →
      Small n γ b f ∧
      MatchedGrid γ b c (pairs n γ f) (Q n γ b f) (V n γ b f) (S n γ b f) ∧
      ∃ q v, Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v ∧
        midSamples n (entropy γ ∘ field γ q v (S n γ b f) 12) = S n γ b f := by
  obtain ⟨δ,η,C,hδ,hη,hC,H⟩ := finish hg hR
  obtain ⟨ε,hε,hsm⟩ := small hg
  have hβ := beta_pos hg
  have hF : 0 < factor γ := by have := shockCoeff_pos hg; unfold factor gain; positivity
  refine ⟨min ε (min η (min (δ/factor γ) (min (beta γ/512) (1/8)))),C,by positivity,hC,?_⟩
  intro n c b f hn hb hbc hc hc' hf hv hm
  simp only [le_min_iff] at hc'
  have hb' := hbc.trans hc'.2.2.2.2
  have hs := hsm hn hb (by linarith only [hb']) hc hc'.1 hf
  have g := hs.grid hg hb hb' hc hc'.2.2.2.1 hm
  obtain ⟨q,v,H'⟩ := H g (hbc.trans hc'.2.1)
    ((hs.first hg hb hb' g 0).trans ((le_div_iff₀' hF).mp (hbc.trans hc'.2.2.1))) hv
  exact ⟨hs,g,q,v,H',sampled hg hn H'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {k : ℕ}

set_option maxHeartbeats 800000 in
/-- Apply matching to the *incoming* middle means. Continuity of
the traces themselves in a strong BV norm is not required. Only the
finite samples and auxiliary update must be continuous. -/
theorem match_finish (hg : 1 < γ) (hR : 0 < R) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧
    ∀ {n k j : ℕ} {b c C D : ℝ}, IsCompact K → Convex ℝ K → K.Nonempty →
    0 < n → 0 < k → 0 < j → 0 < b → b ≤ c → c ≤ ε →
    0 ≤ C → 0 ≤ D → C*√c ≤ 1/2 → D*(c*b) ≤ 1 →
    errorFactor γ C D ≤ R → (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 →
    ∀ (W : trialDomain n (√c*b) K → Profile)
      (star : trialDomain n (√c*b) K → CellMeans n)
      (move : trialDomain n (√c*b) K → K),
      Continuous (fun x => pairs n γ (W x)) → Continuous (fun x => ent n γ (W x)) →
      Continuous star → Continuous move →
      (∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
        Forward γ C D c b j x.val.1 (pairs n γ (W x)) (ent n γ (W x)) ∧
        Near 1 (reference γ) (c*b) (W x)) →
      (∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
        ∃ z : ℝ → ℝ, star x = midSamples n z ∧ Differentiable ℝ z ∧ Antitone z ∧
          eVariationOn z univ ≤ ENNReal.ofReal (R*b^6) ∧
          ∀ i : Fin (10*(n+1)*k), ∀ y ∈ meshCell n k i.val, y ∈ Set.Ioo 0 1 →
            meshWeights k c b (meanJumps (pairs n γ (W x))) i / meshWidth n k ≤ -deriv z y) →
      ∃ x, move x = (⟨x.val.2,x.property.2⟩ : K) ∧
        (∑ i, ‖meanJumps (pairs n γ (W x)) i‖) ≤ D^6*c^5*b^7 ∧
        Small n γ b (W x) ∧
        MatchedGrid γ b c (pairs n γ (W x)) (Q n γ b (W x)) (V n γ b (W x)) (S n γ b (W x)) ∧
        ∃ q v, Finished γ b L (Q n γ b (W x)) (V n γ b (W x)) (S n γ b (W x)) q v ∧
          adjacent (star x) =
            adjacent (midSamples n (entropy γ ∘ field γ q v (S n γ b (W x)) 12)) := by
  obtain ⟨ε,L,hε,hL,H⟩ := from_trace hg hR
  obtain ⟨δ,hδ,hsm⟩ := small hg
  refine ⟨min ε (min δ (1/4)),L,by positivity,hL,?_⟩
  intro n k j b c C D hK hv hne hn hk hj hb hbc hc hC hD hs hd hR' hcut W star move
    hu hst hstar hm hf hr
  obtain ⟨hcε,hcδ,hc'⟩ : c ≤ ε ∧ c ≤ δ ∧ c ≤ 1/4 := by simpa only [le_min_iff] using hc
  have hc₀ := hb.trans_le hbc
  have hsp (x) (hx : move x = (⟨x.val.2,x.property.2⟩ : K)) :=
    (hsm (n := n) hn hb (by linarith only [hbc,hc']) hc₀ hcδ (hf x hx).2).speed
  obtain ⟨x,hx,hvar,z,hz,hadj,_,htv,hmatch⟩ :=
    match_series hK hv hne hn hk hj hg hb hbc hc' hC hD hs hd hR' hcut
      (fun x => pairs n γ (W x)) (fun x => ent n γ (W x)) star move hu hst hstar hm
      (fun y hy => ⟨(hf y hy).1,hsp y hy⟩) hr
  have he : z = strength n γ b (W x) := by
    funext i
    obtain ⟨a,_,_,_,_,hunique⟩ := incident_strength hg hb (hsp x hx i)
    exact (hunique _ (hz i).2.1).trans (hunique _ (drive_spec hg hb (hsp x hx i)).2.1).symm
  subst z
  obtain ⟨h,g,q,v,H',hsamp⟩ := H (n := n) hn hb hbc hc₀ hcε (hf x hx).2 htv hmatch
  exact ⟨x,hx,hvar,h,g,q,v,H',by rw [hsamp]; exact hadj⟩


/-- The entropy offset in the actual stitched trajectory propagates
through averaging, the terminal shock and stationary transport. -/
theorem entropy_bound (hg : 1 < γ) (hn : 0 < n) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hs : Small n γ b f)
    (hi : IntegrableOn (sal γ f) (Ioo 0 1))
    (hf : ∀ᵐ x ∂dx 1, |entropy γ (f x) - entropy γ (reference γ)| ≤ D)
    (H : Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v)
    (p) (hp : p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b)) :
    |entropy γ (field γ q v (S n γ b f) p.2 p.1) - entropy γ (reference γ)| ≤
      D + gain γ*b^3 + C*b^6 := by
  let z := entropy γ (reference γ)
  have hN : 2 ≤ n+1 := by omega
  have hm := midCell_subset hN (show 0 < n+1 by omega)
  have he : |ent n γ f 0 - z| ≤ D := by
    have hi' : IntegrableOn (fun _ => z) (midCell (n+1) 0) := integrableOn_const (by simp [midCell])
    have heq : midMean (n+1) 0 (fun x => sal γ f x-z) = ent n γ f 0-z := by
      rw [midMean,integral_sub (hi.mono_set hm) hi',smul_sub,setIntegral_const,
        midCell_volume hN,smul_smul,mul_one_div_cancel (by positivity),one_smul]
      rfl
    rw [← heq,← Real.norm_eq_abs,midMean,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hh : ∀ᵐ x ∂volume.restrict (midCell (n+1) 0), ‖sal γ f x-z‖ ≤ D := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hm) hf] with x hx
      rw [Real.norm_eq_abs]
      exact hx
    refine (mul_le_mul_of_nonneg_left
      (norm_setIntegral_le_of_norm_le_const_ae (by simp [midCell]) hh) (by positivity)).trans_eq ?_
    rw [midCell_volume hN]
    field_simp
  have h := H.amplitude p hp
  rw [rangeAt,Prod.dist_eq,max_le_iff,Real.dist_eq] at h
  have hj := hs.increase hg hb hb' 0
  rw [field,gasState_entropy hg]
  refine (abs_sub_le _ (S n γ b f 0) _).trans ?_
  have hG := abs_sub_le (S n γ b f 0) (ent n γ f 0) z
  rw [abs_of_pos hj.1] at hG
  unfold z at hG he
  linarith only [h.2,he,hG,hj.2]

set_option maxHeartbeats 500000 in
/-- A uniform physical-state budget in the outgoing domain, and on
the complete horizontal slices from time seven to twelve. -/
theorem budget (hg : 1 < γ) (hC : 0 < C) :
    ∃ L : ℝ, 0 < L ∧ ∀ {n : ℕ} {b c : ℝ} {f : Profile} {q v : Tilt.Plane → ℝ},
      0 < b → b ≤ 1/8 → Small n γ b f →
      MatchedGrid γ b c (pairs n γ f) (Q n γ b f) (V n γ b f) (S n γ b f) →
      Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v →
      (∀ p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b),
        ‖field γ q v (S n γ b f) p.2 p.1 - reference γ‖ ≤ L*b) ∧
      ∀ s ∈ Icc (7:ℝ) 12, Near 1 (reference γ) (L*b) (field γ q v (S n γ b f) s) := by
  let z := FinishStrip12.center γ
  have hF : 0 < factor γ := by have := shockCoeff_pos hg; unfold factor gain; positivity
  let A := C + factor γ
  have hA : 0 < A := add_pos hC hF
  have he : gas γ z = reference γ := by
    have hp : pressure γ (reference γ) = 1 :=
      pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
    have hu : Physical γ (reference γ) := physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
    have hh := gasState_surj hg hu
    rw [hp,log_one] at hh
    exact hh
  obtain ⟨J,hJ⟩ := (gas_smooth γ).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall z A) (isCompact_closedBall _ _)
  refine ⟨J*A + C,by positivity,?_⟩
  intro n b c f q v hb hb' hs g H
  have hb₁ : b ≤ 1 := by linarith
  have hp : b^6 ≤ b := pow_le_of_le_one hb.le hb₁ (by decide)
  have hnorm (p) (h : p ∈ Tilt.strip 1 1 6 14 (d γ b) (r γ b)) :
      ‖field γ q v (S n γ b f) p.2 p.1 - reference γ‖ ≤ J * (A*b) := by
    let w := rangeAt q v (S n γ b f) p
    have hx : dist w z ≤ A*b := by
      rw [show A*b = C*b + factor γ*b by unfold A; ring]
      exact (dist_triangle _ _ _).trans (add_le_add
        ((H.amplitude p h).trans (mul_le_mul_of_nonneg_left hp hC.le)) (hs.first hg hb hb' g 0))
    rw [← dist_eq_norm,← he]
    exact (hJ.dist_le_mul w (mem_closedBall.mpr (hx.trans (mul_le_of_le_one_right hA.le hb₁)))
      z (mem_closedBall_self hA.le)).trans (mul_le_mul_of_nonneg_left hx J.coe_nonneg)
  constructor
  · intro p h
    exact (hnorm p h).trans (by linarith only [mul_pos hC hb])
  intro s hs'
  have hl : 6+d γ b*(1-0) ≤ s := by
    have hd : d γ b ≤ 1 := inv_chi_le hg hb
    linarith only [hd,hs'.1]
  have hv := (H.spatial zero_le_one le_rfl hl hs'.2).2
  have hv' := (eVariationOn.mono _ Ioo_subset_Icc_self).trans hv
  have hi := bv_unit_integrable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv')
  refine ⟨hi,?_⟩
  have hn : eLpNorm (fun x => field γ q v (S n γ b f) s x - reference γ) ∞ (dx 1)
      ≤ ENNReal.ofReal (J*(A*b)) := by
    have hmeas : AEStronglyMeasurable (fun x => field γ q v (S n γ b f) s x - reference γ) (dx 1) :=
      hi.aestronglyMeasurable.sub aestronglyMeasurable_const
    rw [eLpNorm_exponent_top hmeas]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm (x,s) (inside g hx.1.le hx.2.le hl hs'.2))
  refine (add_le_add hn (show tv 1 _ ≤ _ from iInf_le_of_le ⟨_,Filter.EventuallyEq.rfl⟩ hv')).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left hp hC.le])

end Glass.IncidentStrip12


