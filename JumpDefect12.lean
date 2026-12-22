import IncidentStrip12

/-! §6, after (6.12). A nonlinear jump cost may vanish at the joint
middle means without vanishing in the smoothing gaps. Integrate its
local Lipschitz oscillation over the full cells, using the disjoint
variation estimate in Paper.Sections.InterpError. -/
open Set Real Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace Glass.JumpDefect12
open New12 New12.Trains FinishStrip12 IncidentStrip12
local notation "I" => Ioo (0:ℝ) 1

section Abstract
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

theorem summed_cost {N : ℕ} (hN : 2 ≤ N) {f : ℝ → E} {D : E → ℝ}
    {M : ℝ} {K : ℝ≥0} (hf : BoundedVariationOn f I) (hm : ∀ x ∈ I, ‖f x‖ ≤ M)
    (hD : LipschitzOnWith K D (closedBall 0 M))
    (he : ∀ j < N, D (midMean N j f) = 0) :
    IntegrableOn (D ∘ f) I ∧
    (∫ x in I, D (f x)) ≤ K*(eVariationOn f I).toReal / N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let a (j : ℕ) := (j:ℝ)/N
  let B (j : ℕ) := I ∩ Icc (a j) (a (j+1))
  let v (j : ℕ) := (eVariationOn f (B j)).toReal
  have hinc : StrictMono a := fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) hn
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a N = 1 := div_self hn.ne'
  have ha (j : ℕ) : a (j+1) - a j = 1/N := by simp [a, ← sub_div]
  have hsub (j : ℕ) (hj : j < N) : Ioo (a j) (a (j+1)) ⊆ I :=
    Ioo_subset_Ioo (h0 ▸ hinc.monotone (Nat.zero_le j)) (h1 ▸ hinc.monotone hj)
  have hmid (j : ℕ) (hj : j < N) : midCell N j ⊆ B j := by
    intro y hy
    refine ⟨midCell_subset hN hj hy,?_,?_⟩
    · exact (div_le_div_of_nonneg_right
        (show (j:ℝ) ≤ (j:ℝ)+1/4 by linarith) hn.le).trans hy.1.le
    · exact hy.2.le.trans (div_le_div_of_nonneg_right
        (show (j:ℝ)+3/4 ≤ ((j+1:ℕ):ℝ) by push_cast; linarith) hn.le)
  have hsum : ∑ j ∈ Finset.range N, v j ≤ (eVariationOn f I).toReal := by
    have hpt (j : ℕ) (hj : 0 < j) (hjn : j < N) : a j ∈ I :=
      ⟨h0 ▸ hinc hj,h1 ▸ hinc hjn⟩
    have hc (j : ℕ) (_ : j ∈ Finset.range N) : eVariationOn f (B j) ≠ ∞ :=
      hf.mono inter_subset_left
    unfold v
    rw [← ENNReal.toReal_sum hc]
    unfold B
    rw [eVariationOn.sum f hinc.monotone hpt]
    exact ENNReal.toReal_mono hf (eVariationOn.mono _ inter_subset_left)
  have hmap : MapsTo f I (closedBall 0 M) := fun x hx => mem_closedBall_zero_iff.mpr (hm x hx)
  have hi : IntegrableOn (D ∘ f) I :=
    bv_unit_integrable (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf)
      (hD.comp_eVariationOn_le hmap))
  have hpiece (j : ℕ) (hj : j < N) : IntervalIntegrable (D ∘ f) volume (a j) (a (j+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hinc (Nat.lt_succ_self j)).le).mpr
      (hi.mono_set (hsub j hj))
  have hcell (j : ℕ) (hj : j < N) :
      (∫ x in a j..a (j+1), (D ∘ f) x) ≤ (1/(N:ℝ)) * (K * v j) := by
    have hb (x : ℝ) (hx : x ∈ Ioo (a j) (a (j+1))) : (D ∘ f) x ≤ K * v j := by
      have hx' : x ∈ B j := ⟨hsub j hj hx,Ioo_subset_Icc_self hx⟩
      have he' := hD.dist_le_mul _ (hmap (hsub j hj hx)) (midMean N j f)
        (mem_closedBall_zero_iff.mpr (midMean_norm_bound hN hj hm))
      rw [he j hj,dist_zero_right,dist_eq_norm_sub] at he'
      exact (le_abs_self _).trans (he'.trans (mul_le_mul_of_nonneg_left
        (midMean_oscillation hN inter_subset_left (hmid j hj) hf hx') K.coe_nonneg))
    have ht := intervalIntegral.integral_mono_on_of_le_Ioo (hinc (Nat.lt_succ_self j)).le
      (hpiece j hj) (intervalIntegrable_const (c := K * v j)) hb
    rwa [intervalIntegral.integral_const,ha j,smul_eq_mul] at ht
  have ht := intervalIntegral.sum_integral_adjacent_intervals hpiece
  rw [h0,h1,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at ht
  refine ⟨hi,?_⟩
  change (∫ x in I, (D ∘ f) x) ≤ _
  rw [← ht]
  refine (Finset.sum_le_sum (fun j hj => hcell j (Finset.mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum K.coe_nonneg) hn.le

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] in
theorem join_var {s : Set ℝ} {f : ℝ → E} {g : ℝ → F} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : eVariationOn f s ≤ ENNReal.ofReal A) (hg : eVariationOn g s ≤ ENNReal.ofReal B) :
    eVariationOn (fun x => (f x,g x)) s ≤ ENNReal.ofReal (A+B) := by
  rw [ENNReal.ofReal_add ha hb]
  apply iSup_le
  rintro ⟨k,⟨w,hw,hm⟩⟩
  refine le_trans ?_ (add_le_add ((eVariationOn.sum_le (f := f) (n := k) hw hm).trans hf)
    ((eVariationOn.sum_le (f := g) (n := k) hw hm).trans hg))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Prod.edist_eq]
  exact max_le le_self_add le_add_self

theorem join_mean {f : ℝ → E} {g : ℝ → F} {N j : ℕ} (hN : 2 ≤ N) (hj : j < N)
    (hf : BoundedVariationOn f I) (hg : BoundedVariationOn g I) :
    midMean N j (fun x => (f x,g x)) = (midMean N j f,midMean N j g) := by
  have h := midCell_subset hN hj
  rw [midMean,integral_pair ((bv_unit_integrable hf).mono_set h) ((bv_unit_integrable hg).mono_set h)]
  rfl
end Abstract


variable {γ b c C R : ℝ} {n : ℕ} {f : Profile} {q v : Tilt.Plane → ℝ}

def cost (γ b : ℝ) (U W : State) :=
  dist (gammaFlux γ b U) (gammaFlux γ b W) + max (entropy γ U - entropy γ W) 0

def loss (γ b : ℝ) (z : Coord × Coord) := cost γ b (gas γ z.1) (gas γ z.2)

theorem loss_lip (hg : 1 < γ) (M : ℝ) :
    ∃ K : ℝ≥0, ∀ b ∈ Icc (0:ℝ) 1,
      LipschitzOnWith K (loss γ b) (closedBall 0 M) := by
  obtain ⟨L,hL,hg'⟩ := stateTilt_lip hg M
  refine ⟨⟨2*L+2,by positivity⟩,?_⟩
  intro b hb
  have h (x y : Coord × Coord) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
      loss γ b x - loss γ b y ≤ (2*L+2)*dist x y := by
    have hp : dist x.1 y.1 ≤ dist x y := by
      conv_rhs => rw [Prod.dist_eq]
      exact le_max_left _ _
    have hq : dist x.2 y.2 ≤ dist x y := by
      conv_rhs => rw [Prod.dist_eq]
      exact le_max_right _ _
    have ht : dist (stateTilt γ b x.1) (stateTilt γ b x.2) ≤
        dist (stateTilt γ b y.1) (stateTilt γ b y.2) + 2*L*dist x y := by
      have h₁ := (hg' b hb _ _ ((norm_fst_le x).trans hx) ((norm_fst_le y).trans hy)).trans
        (mul_le_mul_of_nonneg_left hp hL.le)
      have h₂ := (hg' b hb _ _ ((norm_snd_le x).trans hx) ((norm_snd_le y).trans hy)).trans
        (mul_le_mul_of_nonneg_left hq hL.le)
      rw [dist_comm] at h₂
      linarith only [h₁,h₂,dist_triangle (stateTilt γ b x.1) (stateTilt γ b y.1)
        (stateTilt γ b x.2),dist_triangle (stateTilt γ b y.1) (stateTilt γ b y.2)
        (stateTilt γ b x.2)]
    have hs : max (x.1.2-x.2.2) 0 ≤ max (y.1.2-y.2.2) 0 + 2*dist x y := by
      have hs₁ : |x.1.2-y.1.2| ≤ dist x y := by
        rw [← Real.dist_eq]
        rw [Prod.dist_eq] at hp
        exact (le_max_right _ _).trans hp
      have hs₂ : |x.2.2-y.2.2| ≤ dist x y := by
        rw [← Real.dist_eq]
        rw [Prod.dist_eq] at hq
        exact (le_max_right _ _).trans hq
      exact max_le (by linarith only [abs_le.mp hs₁,abs_le.mp hs₂,le_max_left (y.1.2-y.2.2) 0])
        (add_nonneg (le_max_right _ _) (by positivity))
    simp only [loss,cost,gas,gasState_entropy hg]
    unfold stateTilt at ht
    linarith only [ht,hs]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq,abs_le]
  rw [mem_closedBall_zero_iff] at hx hy
  have h' := h y x hy hx
  rw [dist_comm] at h'
  exact ⟨by change -((2*L+2)*dist x y) ≤ _; linarith only [h'],h x y hx hy⟩

set_option maxHeartbeats 600000 in
theorem post_tv :
    ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ} {γ b c : ℝ} {u : Fin (n+1) → ℝ × ℝ}
      {Q V S : CellMeans n}, MatchedGrid γ b c u Q V S → ∀ A : Set ℝ,
      eVariationOn (seed Q V S) A ≤ ENNReal.ofReal (D*‖adjacent S‖) := by
  have hs : ContDiffOn ℝ 1 Real.log (Icc (1/2:ℝ) 2) :=
    contDiffOn_id.log fun x hx => (show 0 < x by linarith only [hx.1]).ne'
  obtain ⟨K,hK⟩ := hs.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K*4+8+1,by positivity,?_⟩
  intro n γ b c u Q V S g A
  obtain ⟨hp,hv,he⟩ := g.smooth_variation A
  have ht : MapsTo (middleInterp (press Q)) A (Icc (1/2:ℝ) 2) := by
    intro x _
    obtain ⟨w,hw,hs,hh⟩ := middle_weights n x
    rw [hh]
    constructor
    · calc
        _ = ∑ i, w i*(1/2) := by rw [← Finset.sum_mul,hs,one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (g.sample i).band.1 (hw i)
    · calc
        _ ≤ ∑ i, w i*2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (g.sample i).band.2 (hw i)
        _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
  have hq := (hK.comp_eVariationOn_le ht).trans (mul_le_mul_right hp _)
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul K.coe_nonneg] at hq
  have hj := join_var (mul_nonneg K.coe_nonneg (show 0 ≤ 4 * ‖adjacent S‖ by positivity))
    (show 0 ≤ 8*‖adjacent S‖ by positivity) hq hv
  have hk := join_var (show 0 ≤ K*(4*‖adjacent S‖)+8*‖adjacent S‖ by positivity)
    (norm_nonneg _) hj he
  rw [show (K*4+8+1)*‖adjacent S‖ = K*(4*‖adjacent S‖)+8*‖adjacent S‖+‖adjacent S‖ by ring]
  exact hk


def back (γ b : ℝ) (q v : Tilt.Plane → ℝ) (S : CellMeans n) (x : ℝ) :=
  field γ q v S (6+(1-x)/chi γ b) x

theorem back_eq (H : Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v)
    (x : ℝ) :
    back γ b q v (S n γ b f) x = gas γ (seed (Q n γ b f) (V n γ b f) (S n γ b f) x) := by
  have ht := H.solution.1 x
  rw [show 6-d γ b*(x-1) = 6+(1-x)/chi γ b by unfold d; ring] at ht
  unfold back field gas
  rw [show q (_,_) = _ from congrArg Prod.fst ht,show v (_,_) = _ from congrArg Prod.snd ht]
  rfl

theorem sample_zero (hg : 1 < γ) (hb : 0 < b) (h : Small n γ b f)
    (H : Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v) (i : Fin (n+1)) :
    let a : Coord := (pairs n γ f i,ent n γ f i)
    let z : Coord := ((Q n γ b f i,V n γ b f i),S n γ b f i)
    loss γ b (a,z) = 0 := by
  intro a z
  let x := (i.val+1/2:ℝ)/(n+1:ℝ)
  have hx : x ∈ midCell (n+1) i.val := by
    unfold midCell
    push_cast
    exact ⟨div_lt_div_of_pos_right (by linarith) (by positivity),
      div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  have he : back γ b q v (S n γ b f) x = gas γ z := by
    have hm : x ∈ Icc (((i.val:ℝ)+1/4)/(n+1:ℝ)) (((i.val:ℝ)+3/4)/(n+1:ℝ)) := by
      simpa only [midCell,Nat.cast_add,Nat.cast_one] using Ioo_subset_Icc_self hx
    rw [back_eq H,seed,middleInterp_middle _ i hm,middleInterp_middle _ i hm,
      middleInterp_middle _ i hm,press,log_exp]
  have hr : normalFlux γ b (back γ b q v (S n γ b f) x) = normalFlux γ b (gas γ a) ∧
      0 < chi γ b * (entropy γ (back γ b q v (S n γ b f) x) - entropy γ (gas γ a)) :=
    sample_rh h hg hb H i hx
  rw [he] at hr
  have hs := sub_pos.mp (pos_of_mul_pos_right hr.2 (chi_pos hg b).le)
  change cost γ b (gas γ a) (gas γ z) = 0
  rw [cost,gammaFlux_eq hg,gammaFlux_eq hg,hr.1,dist_self,
    max_eq_right (sub_nonpos.mpr hs.le),zero_add]

def data (γ : ℝ) (f : Profile) (x : ℝ) : Coord := (incoming γ f x,sal γ f x)

theorem mean_zero (hg : 1 < γ) (hb : 0 < b) (hn : 0 < n) (h : Small n γ b f)
    (H : Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v)
    {g : Profile} (he : SliceEq 1 f g) (hv : BoundedVariationOn (data γ g) I)
    (hz : BoundedVariationOn (seed (Q n γ b f) (V n γ b f) (S n γ b f)) I)
    (j) (hj : j < n+1) :
    loss γ b (midMean (n+1) j (fun x =>
      (data γ g x, seed (Q n γ b f) (V n γ b f) (S n γ b f) x))) = 0 := by
  let i : Fin (n+1) := ⟨j,hj⟩
  have hN : 2 ≤ n+1 := by omega
  have hcell := midCell_subset hN hj
  let z := seed (Q n γ b f) (V n γ b f) (S n γ b f)
  have hlo : midMean (n+1) j z = ((Q n γ b f i,V n γ b f i),S n γ b f i) := by
    have heq : EqOn z (fun _ => ((Q n γ b f i,V n γ b f i),S n γ b f i)) (midCell (n+1) j) := by
      intro x hx
      have hm : x ∈ Icc (((i.val:ℝ)+1/4)/(n+1:ℝ)) (((i.val:ℝ)+3/4)/(n+1:ℝ)) := by
        simpa only [midCell,Nat.cast_add,Nat.cast_one,i] using Ioo_subset_Icc_self hx
      simp only [z,seed,middleInterp_middle _ i hm,press,log_exp]
    rw [midMean,setIntegral_congr_fun (show MeasurableSet (midCell (n+1) j) from measurableSet_Ioo) heq,setIntegral_const,midCell_volume hN,
      smul_smul,mul_one_div_cancel (by positivity),one_smul]
  have hfg : f =ᵐ[volume.restrict (midCell (n+1) j)] g :=
    ae_mono (Measure.restrict_mono_set volume hcell) he
  have hi := (bv_unit_integrable hv).mono_set hcell
  have hhi : midMean (n+1) j (data γ g) = (pairs n γ f i,ent n γ f i) := by
    have h₁ : ∫ x in midCell (n+1) j, incoming γ g x = ∫ x in midCell (n+1) j, incoming γ f x := by
      apply integral_congr_ae
      filter_upwards [hfg] with x hx
      simp only [incoming,hx]
    have h₂ : ∫ x in midCell (n+1) j, sal γ g x = ∫ x in midCell (n+1) j, sal γ f x := by
      apply integral_congr_ae
      filter_upwards [hfg] with x hx
      simp only [sal,hx]
    have ha : IntegrableOn (incoming γ g) (midCell (n+1) j) := hi.fst
    have hs : IntegrableOn (sal γ g) (midCell (n+1) j) := hi.snd
    unfold data
    rw [midMean,integral_pair ha hs,h₁,h₂]
    rfl
  rw [join_mean hN hj hv hz,hhi]
  change loss γ b (_,midMean (n+1) j z) = _
  rw [hlo]
  exact sample_zero hg hb h H i


set_option maxHeartbeats 900000 in
/-- The integral is over the whole interface, including all the smoothing
gaps. The error measures both Euler flux and negative physical production.
ρ can be taken to be c*b for the stitched trace. -/
theorem residual (hg : 1 < γ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧
    ∀ {n : ℕ} {ρ b c C : ℝ} {f : Profile} {q v : Tilt.Plane → ℝ},
    0 < n → 0 < b → b ≤ 1/8 → 0 < ρ → ρ ≤ ε → Near 1 (reference γ) ρ f →
    Small n γ b f →
    MatchedGrid γ b c (pairs n γ f) (Q n γ b f) (V n γ b f) (S n γ b f) →
    ‖adjacent (S n γ b f)‖ ≤ 1 →
    Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v →
    let J := fun x => cost γ b (f x) (back γ b q v (S n γ b f) x)
    Integrable J (dx 1) ∧
    (∫ x, J x ∂dx 1) ≤ L*(ρ+‖adjacent (S n γ b f)‖)/(n+1:ℝ) := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ε,A,hε,hA,H⟩ := initial_coordinates hg hp
  obtain ⟨D,hD,hpost⟩ := post_tv
  let p := FinishStrip12.center γ
  let M := max (A*ε+|entropy γ (reference γ)|) (D+factor γ+‖p‖)
  obtain ⟨K,hK⟩ := loss_lip hg M
  let L := 1 + (K:ℝ)*(3*A+D)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨ε,L,hε,hL,?_⟩
  intro n ρ b c C f q v hn hb hb' hρ hρ' hf hs g hS hstrip J
  have hb₁ : b ≤ 1 := by linarith
  obtain ⟨w,he,hw,_,h₁,h₂,h₃⟩ := H hρ hρ' hf
  let z := seed (Q n γ b f) (V n γ b f) (S n γ b f)
  let T := ‖adjacent (S n γ b f)‖
  let F := fun x => (data γ w x,z x)
  have htv : eVariationOn (data γ w) I ≤ ENNReal.ofReal (3*A*ρ) := by
    rw [show 3*A*ρ = (A*ρ + A*ρ)+A*ρ by ring]
    exact join_var (by positivity) (by positivity) (join_var (by positivity) (by positivity)
      h₁.2 h₂.2) h₃.2
  have hv : BoundedVariationOn (data γ w) I := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htv
  have hz : BoundedVariationOn z I := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpost g I)
  have htot : eVariationOn F I ≤ ENNReal.ofReal (3*A*ρ + D*T) :=
    join_var (by positivity) (mul_nonneg hD.le (norm_nonneg _)) htv (hpost g I)
  have hfin : BoundedVariationOn F I := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot
  have hm (x : ℝ) (hx : x ∈ I) : ‖F x‖ ≤ M := by
    rw [show F x = (data γ w x,z x) from rfl,Prod.norm_def]
    refine max_le_max ?_ ?_
    · have hp' : pressure γ (reference γ) = 1 :=
        pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
      have hw₁ := h₁.1 x hx
      have hw₂ := h₂.1 x hx
      rw [hp',log_one,sub_zero] at hw₁
      rw [show reference γ 1 = 0 from rfl,sub_zero] at hw₂
      have hle := mul_le_mul_of_nonneg_left hρ' hA.le
      have hle' := hle.trans (le_add_of_nonneg_right (abs_nonneg (entropy γ (reference γ))))
      rw [data,incoming,sal,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
        Real.norm_eq_abs,Real.norm_eq_abs]
      refine max_le (max_le (hw₁.trans hle') (hw₂.trans hle')) ?_
      linarith only [abs_sub_abs_le_abs_sub (entropy γ (w x)) (entropy γ (reference γ)),
        h₃.1 x hx,hle]
    have hdist : dist (z x) (z (-1/4)) ≤ D := by
      have hh := (eVariationOn.edist_le z (mem_univ x) (mem_univ (-1/4))).trans (hpost g univ)
      rw [edist_dist] at hh
      exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD.le (norm_nonneg _))).mp hh).trans
        (mul_le_of_le_one_right hD.le hS)
    have hF : 0 < factor γ := by have := shockCoeff_pos hg; unfold factor gain; positivity
    have hh : dist (z (-1/4)) p ≤ factor γ := by
      unfold z
      rw [left _ _ _ _ le_rfl]
      exact (hs.first hg hb hb' g 0).trans (mul_le_of_le_one_right hF.le hb₁)
    have ha := (dist_triangle _ _ _).trans (add_le_add hdist hh)
    rw [dist_eq_norm_sub] at ha
    exact (norm_le_norm_sub_add _ p).trans (add_le_add ha le_rfl)
  obtain ⟨hi,hbnd⟩ := summed_cost (show 2 ≤ n+1 by omega) hfin hm (hK b ⟨hb.le,hb₁⟩)
    (mean_zero hg hb hn hs hstrip he hv hz)
  have heq : J =ᵐ[dx 1] loss γ b ∘ F := by
    filter_upwards [he] with x hx
    have hfo : gas γ (data γ w x) = w x := gasState_surj hg (hw x).1
    change cost γ b (f x) (back γ b q v (S n γ b f) x) =
      cost γ b (gas γ (data γ w x)) (gas γ (z x))
    rw [hx,back_eq hstrip,hfo]
  refine ⟨hi.congr heq.symm,?_⟩
  rw [integral_congr_ae heq]
  rw [Nat.cast_add,Nat.cast_one] at hbnd
  refine hbnd.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hT : 0 ≤ T := norm_nonneg _
  have hhs := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_ofReal (by positivity)] at hhs
  refine (mul_le_mul_of_nonneg_left hhs K.coe_nonneg).trans ?_
  change _ ≤ L*(ρ+T)
  unfold L
  linarith only [hρ,hT,mul_nonneg (mul_nonneg K.coe_nonneg hA.le) hT,
    mul_nonneg (mul_nonneg K.coe_nonneg hD.le) hρ.le]


/- Refinement at fixed amplitude, with no relation between consecutive
approximations of the incoming trace. -/
open Filter
open scoped Topology

theorem vanishes (hg : 1 < γ) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ {ρ b c C : ℝ} {m : ℕ → ℕ} {f : ℕ → Profile} {q v : ℕ → Tilt.Plane → ℝ},
    0 < b → b ≤ 1/8 → 0 < ρ → ρ ≤ ε → Tendsto m atTop atTop →
    (∀ i, 0 < m i) → (∀ i, Near 1 (reference γ) ρ (f i)) →
    (∀ i, Small (m i) γ b (f i)) →
    (∀ i, MatchedGrid γ b c (pairs (m i) γ (f i)) (Q (m i) γ b (f i))
      (V (m i) γ b (f i)) (S (m i) γ b (f i))) →
    (∀ i, ‖adjacent (S (m i) γ b (f i))‖ ≤ 1) →
    (∀ i, Finished γ b C (Q (m i) γ b (f i)) (V (m i) γ b (f i)) (S (m i) γ b (f i))
      (q i) (v i)) →
    Tendsto (fun i => ∫ x, cost γ b (f i x)
      (back γ b (q i) (v i) (S (m i) γ b (f i)) x) ∂dx 1) atTop (𝓝 0) := by
  obtain ⟨ε,L,hε,hL,h⟩ := residual hg
  refine ⟨ε,hε,?_⟩
  intro ρ b c C m f q v hb hb' hρ hρ' hm hn hf hs g ht H
  have hlim : Tendsto (fun i => (m i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hm)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => add_nonneg dist_nonneg (le_max_right _ _))
    (fun i => ?_) ((tendsto_const_nhds (x := L*(ρ+1))).div_atTop hlim)
  exact (h (hn i) hb hb' hρ hρ' (hf i) (hs i) (g i) (ht i) (H i)).2.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (ht i)) hL.le) (by positivity))

end Glass.JumpDefect12


