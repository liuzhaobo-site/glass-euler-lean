import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Next.VertexVariation
import Paper.Sections.InterpError
import Paper.Basic.Shock

/-! §5. Projection of entropy gains onto a fixed grid. The number of
events, their order and the number of events per edge are unrestricted. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Glass.Gain12

variable {n : ℕ} {ι : Type*} [Fintype ι]

def steps (y a : ι → ℝ) (x : ℝ) := ∑ j, if y j ≤ x then a j else 0

def changeAt (n : ℕ) (f : ℝ → ℝ) (i : Fin n) :=
  midDelta (n+1) (i.val+1) f

def mass (k : ι → Fin n) (r : ι → ℝ) (i : Fin n) :=
  ∑ j, if i = k j then r j else 0

def Localized (k : ι → Fin n) (r y : ι → ℝ) : Prop :=
  ∀ j, r j ≠ 0 →
    |y j - (((k j).val+1 : ℕ) : ℝ)/((n+1:ℕ):ℝ)| ≤ 1/(4*((n+1:ℕ):ℝ))

private theorem unit_int (a : ℝ) (N i : ℕ) :
    IntegrableOn (fun x => if x < a then (0:ℝ) else 1) (midCell N i) := by
  have h : (fun x : ℝ => if x < a then (0:ℝ) else 1) =
      (Ici a).indicator (fun _ => 1) := by
    funext x
    by_cases hx : x < a
    · simp [Set.indicator,hx,not_le.mpr hx]
    · simp [Set.indicator,hx,le_of_not_gt hx]
  rw [h]
  exact (integrableOn_const (C := (1:ℝ)) (by simp [midCell])).indicator measurableSet_Ici

private theorem steps_mean (y a : ι → ℝ) (N i : ℕ) :
    midMean N i (steps y a) =
      ∑ j, a j * midMean N i (fun x => if x < y j then (0:ℝ) else 1) := by
  let H := fun j (x : ℝ) => if x < y j then (0:ℝ) else 1
  have he : steps y a = fun x => ∑ j, a j * H j x := by
    funext x
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : x < y j
    · simp [H,h,not_le.mpr h]
    · simp [H,h,le_of_not_gt h]
  rw [he,midMean,integral_finsetSum _ (fun j _ => (unit_int (y j) N i).const_mul _),
    smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,midMean,smul_eq_mul]

  ring

theorem localized_change {k : ι → Fin n} {r y : ι → ℝ}
    (hn : 0 < n) (hl : Localized k r y) (d : ℝ) (i : Fin n) :
    changeAt n (steps y (fun j => d*r j)) i = d * mass k r i := by
  rw [changeAt,midDelta,steps_mean,steps_mean,← Finset.sum_sub_distrib,mass,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hr : r j = 0
  · simp [hr]
  have hu := midDelta_unitStep (N := n+1) (j := (k j).val+1) (by omega)
    (by omega) (by omega) (hl j hr) (i.val+1) (by omega) (by omega)
  rw [← mul_sub,← midDelta,hu]
  by_cases he : i = k j
  · simp [he]
  · simp [he,show i.val ≠ (k j).val from fun h => he (Fin.ext h)]

private theorem steps_bv (y a : ι → ℝ) :
    BoundedVariationOn (steps y a) (Ioo 0 1) := by
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((eVariationOn.mono (steps y a) (subset_univ _)).trans (vertex_variation y a).2)

private theorem split_change {f g h : ℝ → ℝ} (hn : 0 < n)
    (hg : BoundedVariationOn g (Ioo 0 1)) (hh : BoundedVariationOn h (Ioo 0 1))
    (he : f =ᵐ[volume.restrict (Ioo 0 1)] (fun x => g x + h x)) (i : Fin n) :
    changeAt n f i = changeAt n g i + changeAt n h i := by
  have eq (j : ℕ) (hj : j < n+1) :
      midMean (n+1) j f = midMean (n+1) j g + midMean (n+1) j h := by
    have sub := midCell_subset (N := n+1) (by omega) hj
    unfold midMean
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset sub he),
      integral_add ((bv_unit_integrable hg).mono_set sub)
        ((bv_unit_integrable hh).mono_set sub),smul_add]
  unfold changeAt midDelta
  rw [eq _ (by omega),eq _ (by omega)]
  ring

/-- Transfers (5.9) to all grid edges. Only the retained part d*r
needs localization. An arbitrary number of unretained jumps can occur
at arbitrary locations, and locations can coincide. -/
theorem finite_gain {f g : ℝ → ℝ} {k : ι → Fin n} {r a y : ι → ℝ}
    (hn : 0 < n) (hl : Localized k r y)
    (hg : BoundedVariationOn g (Ioo 0 1))
    (he : f =ᵐ[volume.restrict (Ioo 0 1)] (fun x => g x + steps y a x))
    (d : ℝ) (w : Fin n → ℝ) :
    (∑ i, |changeAt n f i - d*w i|) ≤ (eVariationOn g (Ioo 0 1)).toReal +
      (∑ j, |a j - d*r j|) + |d| * (∑ i, |mass k r i - w i|) := by
  let err := fun j => a j - d*r j
  let b := fun j => d*r j
  let h := fun x => g x + steps y err x
  have htv : eVariationOn (steps y err) (Ioo 0 1) ≤ ENNReal.ofReal (∑ j, |err j|) :=
    (eVariationOn.mono _ (subset_univ _)).trans (vertex_variation y err).2
  obtain ⟨hbv,hbound⟩ := scalar_tv_add_toReal hg htv (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have eq : f =ᵐ[volume.restrict (Ioo 0 1)] (fun x => h x + steps y b x) := by
    filter_upwards [he] with x hx
    rw [hx]
    unfold h steps
    rw [add_assoc,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h' : y j ≤ x <;> simp [err,b,h']
  have hm : (∑ i, |changeAt n h i|) ≤ (eVariationOn g (Ioo 0 1)).toReal + ∑ j, |err j| := by
    have hv := (midSamples_bound (n := n) (by omega) hbv).trans hbound
    simpa only [changeAt,midDelta,midSamples,meanJumps,Fin.val_succ,Fin.val_castSucc,
      Nat.add_sub_cancel,Real.norm_eq_abs,h] using hv
  calc
    _ ≤ ∑ i, (|changeAt n h i| + |d| * |mass k r i - w i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [split_change hn hbv (steps_bv y b) eq, localized_change hn hl d,
        add_sub_assoc,← mul_sub,← abs_mul]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      exact add_le_add hm le_rfl

/-- Each approximation can have its own finite label type. The error
in the retained masses is measured after summing at each intended edge. -/
def Record (n : ℕ) (f : ℝ → ℝ) (d : ℝ) (w : Fin n → ℝ) (B E M : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (k : J → Fin n) (y a r : J → ℝ) (g : ℝ → ℝ),
    Localized k r y ∧ BoundedVariationOn g (Ioo 0 1) ∧
    f =ᵐ[volume.restrict (Ioo 0 1)] (fun x => g x + steps y a x) ∧
    (eVariationOn g (Ioo 0 1)).toReal ≤ B ∧
    (∑ j, |a j - d*r j|) ≤ E ∧ (∑ i, |mass k r i - w i|) ≤ M

theorem Record.bound {f : ℝ → ℝ} {d B E M : ℝ} {w : Fin n → ℝ}
    (h : Record n f d w B E M) (hn : 0 < n) :
    ∑ i, |changeAt n f i - d*w i| ≤ B + E + |d| * M := by
  obtain ⟨J,inst,k,y,a,r,g,hl,hg,he,hB,hE,hM⟩ := h
  exact (finite_gain hn hl hg he d w).trans (add_le_add (add_le_add hB hE)
    (mul_le_mul_of_nonneg_left hM (abs_nonneg _)))

theorem gain_limit {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {d B E M : ℝ} {w : Fin n → ℝ}
    (hn : 0 < n) (hf : IntegrableOn f (Ioo 0 1)) (hi : ∀ l, IntegrableOn (F l) (Ioo 0 1))
    (hc : Tendsto (fun l => ∫ x in Ioo (0:ℝ) 1, ‖F l x - f x‖) atTop (𝓝 0))
    (hr : ∀ l, Record n (F l) d w B E M) :
    ∑ i, |changeAt n f i - d*w i| ≤ B + E + |d| * M := by
  have ht (i : Fin n) : Tendsto (fun l => changeAt n (F l) i) atTop (𝓝 (changeAt n f i)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l =>
      midDelta_l1 (N := n+1) (i := i.val+1) (by omega) (by omega) (hi l) hf) ?_
    simpa only [mul_zero] using hc.const_mul (4*((n+1:ℕ):ℝ))
  exact le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ =>
    ((ht i).sub (tendsto_const_nhds (x := d*w i))).abs))
    (Eventually.of_forall fun l => (hr l).bound hn)

private theorem secant {x y l u : ℝ} (f : ℝ → ℝ)
    (hd : ∀ z ∈ Icc l u, DifferentiableAt ℝ f z)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    ∃ z ∈ Icc l u, f y - f x = deriv f z * (y-x) := by
  have h {s t : ℝ} (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) (hst : s < t) :
      ∃ z ∈ Icc l u, f t - f s = deriv f z * (t-s) := by
    have hsub : Icc s t ⊆ Icc l u := Icc_subset_Icc hs.1 ht.2
    have hh : DifferentiableOn ℝ f (Icc s t) :=
      fun z hz => (hd z (hsub hz)).differentiableWithinAt
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hst hh.continuousOn (hh.mono Ioo_subset_Icc_self)
    exact ⟨z,hsub (Ioo_subset_Icc_self hz),((eq_div_iff (sub_pos.mpr hst).ne').mp he).symm⟩
  rcases lt_trichotomy x y with hlt|heq|hgt
  · exact h hx hy hlt
  · exact ⟨x,hx,by simp [heq]⟩
  obtain ⟨z,hz,he⟩ := h hy hx hgt
  exact ⟨z,hz,by linarith only [he]⟩

/-- (5.9) for one main-shock vertex, with q the relative drift of
the incoming and outgoing moduli from b. No monotonicity of m is used. -/
theorem vertex_error {γ b q x y r : ℝ} (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/4)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hr : 0 ≤ r) (hx : |x-b| ≤ q*b) (hy : |y-b| ≤ q*b) :
    |jump γ y - jump γ x - deriv (jump γ) b * r| ≤
      8*shockCoeff γ*b^2*(|y-x-r| + q*r) := by
  let I := Icc (b-q*b) (b+q*b)
  have hm (s : ℝ) : |s-b| ≤ q*b ↔ s ∈ I := by
    unfold I
    rw [abs_le,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hin (s : ℝ) (hs : s ∈ I) : 0 < s ∧ s ≤ 2*b ∧ s ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right hq' hb.le
    constructor
    · linarith only [hs.1,h,hb]
    constructor <;> linarith only [hs.2,h,hb',hb]
  have hbI : b ∈ I := (hm b).mp (by rw [sub_self,abs_zero]; positivity)
  obtain ⟨z,hz,he⟩ := secant (jump γ) (fun s _ => (jump_deriv hg s).differentiableAt)
    ((hm x).mp hx) ((hm y).mp hy)
  obtain ⟨t,ht,he'⟩ := secant (deriv (jump γ)) (fun s hs =>
    differentiableAt_of_deriv_ne_zero (jump_second_pos hg (hin s hs).1).ne') hbI hz
  have ha := shockCoeff_pos hg
  obtain ⟨hz₀,hz₂,hz'⟩ := hin z hz
  obtain ⟨ht₀,ht₂,ht'⟩ := hin t ht
  obtain ⟨h₁,h₂⟩ := jump_deriv_bounds hg hz₀.le hz'
  have hdz : |deriv (jump γ) z| ≤ 8*shockCoeff γ*b^2 := by
    rw [abs_of_nonneg ((show 0 ≤ shockCoeff γ/4*z^2 by positivity).trans h₁)]
    exact h₂.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀.le hz₂ 2)
      (by positivity : 0 ≤ 2*shockCoeff γ)).trans_eq (by ring))
  have hdt : |deriv (jump γ) z - deriv (jump γ) b| ≤ 8*shockCoeff γ*b^2*q := by
    rw [he',abs_mul,abs_of_pos (jump_second_pos hg ht₀)]
    have h := (jump_second_le hg ht₀.le ht').trans
      (mul_le_mul_of_nonneg_left ht₂ (by positivity))
    refine (mul_le_mul h ((hm z).mpr hz) (abs_nonneg _) (by positivity)).trans ?_
    linarith only [show 0 ≤ shockCoeff γ*b^2*q by positivity]
  rw [he,show deriv (jump γ) z * (y-x) - deriv (jump γ) b*r =
      deriv (jump γ) z * (y-x-r) + (deriv (jump γ) z - deriv (jump γ) b)*r by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,mul_add,← mul_assoc _ q r]
  exact add_le_add (mul_le_mul_of_nonneg_right hdz (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hdt hr)

/-- Main shock traces x and y before and after each vertex at location z.
The remainder g contains all other shock gains and any additive constant. -/
def MainData (n : ℕ) (f : ℝ → ℝ) (γ C c b : ℝ) (w : Fin n → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (k : J → Fin n) (z x y r : J → ℝ) (g : ℝ → ℝ),
    Localized k r z ∧ BoundedVariationOn g (Ioo 0 1) ∧
    f =ᵐ[volume.restrict (Ioo 0 1)]
      (fun u => g u + steps z (fun j => jump γ (y j) - jump γ (x j)) u) ∧
    (eVariationOn g (Ioo 0 1)).toReal ≤ C*c*b^3 ∧
    (∀ j, |x j - b| ≤ C*Real.sqrt c*b ∧ |y j - b| ≤ C*Real.sqrt c*b ∧ 0 ≤ r j) ∧
    (∑ j, r j) ≤ Real.sqrt c*b ∧
    (∑ j, |y j - x j - r j|) ≤ C*c*b ∧
    (∑ i, |mass k r i - w i|) ≤ C*c*b

theorem MainData.record {f : ℝ → ℝ} {γ C c b : ℝ} {w : Fin n → ℝ}
    (h : MainData n f γ C c b w) (hg : 1 < γ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hs : C*Real.sqrt c ≤ 1/2) (hb : 0 < b) (hb' : b ≤ 1/4) :
    Record n f (deriv (jump γ) b) w (C*c*b^3) (16*shockCoeff γ*C*c*b^3) (C*c*b) := by
  obtain ⟨J,inst,k,z,x,y,r,g,hl,hg',he,hv,hm,hr,hδ,hw⟩ := h
  refine ⟨J,inst,k,z,_,r,g,hl,hg',he,hv,?_,hw⟩
  have ha := shockCoeff_pos hg
  have hq : 0 ≤ C*Real.sqrt c := by positivity
  calc
    _ ≤ ∑ j, 8*shockCoeff γ*b^2*(|y j-x j-r j| + C*Real.sqrt c*r j) :=
      Finset.sum_le_sum fun j _ =>
        vertex_error hg hb hb' hq hs (hm j).2.2 (hm j).1 (hm j).2.1
    _ ≤ 8*shockCoeff γ*b^2*(C*c*b + C*Real.sqrt c*(Real.sqrt c*b)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add hδ
        (mul_le_mul_of_nonneg_left hr hq)) (by positivity)
    _ = _ := by
      rw [← mul_assoc (C*Real.sqrt c),mul_assoc C (Real.sqrt c) (Real.sqrt c),Real.mul_self_sqrt hc]
      ring

/-- (5.10), on any fixed grid, with an explicit constant independent
of the number of cells, events and labels. The L¹ convergence is for
the complete gain. No convergence of individual labels is required. -/
theorem cubic_limit {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {γ C c b : ℝ} {w : Fin n → ℝ}
    (hn : 0 < n) (hg : 1 < γ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hs : C*Real.sqrt c ≤ 1/2) (hb : 0 < b) (hb' : b ≤ 1/4)
    (hf : IntegrableOn f (Ioo 0 1)) (hi : ∀ l, IntegrableOn (F l) (Ioo 0 1))
    (ht : Tendsto (fun l => ∫ x in Ioo (0:ℝ) 1, ‖F l x - f x‖) atTop (𝓝 0))
    (hr : ∀ l, MainData n (F l) γ C c b w) :
    ∑ i, |changeAt n f i - deriv (jump γ) b * w i| ≤
      (1 + 18*shockCoeff γ)*C*c*b^3 := by
  have ha := shockCoeff_pos hg
  obtain ⟨hd,hd'⟩ := jump_deriv_bounds hg hb.le (by linarith only [hb'])
  refine (gain_limit hn hf hi ht (fun l => (hr l).record hg hC hc hs hb hb')).trans ?_
  rw [abs_of_nonneg ((show 0 ≤ shockCoeff γ/4*b^2 by positivity).trans hd)]
  linarith only [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ C*c*b)]

end Glass.Gain12

