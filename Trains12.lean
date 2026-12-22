import Fixed12
import Paper.Sections.Inverse
import Gain12
import Bounds12
import Next.MeanBounds
import Next.IncidentChart

/-! §6. Signed acoustic trains and the terminal error. The number n
is the number of internal edges, so n+1 is the number of coarse cells. -/
open MeasureTheory Real Filter Set Finset Metric
open scoped ENNReal Topology
noncomputable section
namespace Glass.New12.Trains
variable {γ b c C D E R : ℝ} {n j : ℕ} {a : Strengths n}

def left (a : Strengths n) (i : Fin n) := max (a i) 0
def right (a : Strengths n) (i : Fin n) := max (-a i.rev) 0

theorem split_mass (a : Strengths n) :
    (∑ i, left a i) + (∑ i, right a i) = ‖a‖ := by
  have hr := Equiv.sum_comp (Fin.revPerm (n := n)) (fun i : Fin n => max (-a i) 0)
  change (∑ i, left a i) + (∑ i, max (-a (Fin.revPerm i)) 0) = _
  rw [hr,← sum_add_distrib,strengths_norm]
  refine sum_congr rfl fun i _ => ?_
  unfold left
  rcases le_total (a i) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]

def pair (ha : ‖a‖ ≤ √c*b)
    {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (hx' : ∀ i, x i ∈ Icc (0:ℝ) (1/2)) (hy' : ∀ i, y i ∈ Icc (0:ℝ) (1/2)) :
    TrainData n c b × TrainData n c b :=
  let hl (i : Fin n) : 0 ≤ left a i := le_max_right _ _
  let hr (i : Fin n) : 0 ≤ right a i := le_max_right _ _
  let h := (split_mass a).trans_le ha
  (⟨left a,x,hl,(le_add_of_nonneg_right (sum_nonneg (fun i _ => hr i))).trans h,hx,hx'⟩,
   ⟨right a,y,hr,(le_add_of_nonneg_left (sum_nonneg (fun i _ => hl i))).trans h,hy,hy'⟩)

def rev (f : ℝ → ℝ) (x : ℝ) := f (1-x)
def dif (n : ℕ) (f : ℝ → ℝ) := adjacent (midSamples n f)

theorem sample_reflect (f : ℝ → ℝ) (i : Fin (n+1)) :
    midSamples n (rev f) i = midSamples n f i.rev := by
  have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hord (k : ℕ) : ((k:ℝ)+1/4)/((n+1:ℕ):ℝ) ≤ ((k:ℝ)+3/4)/((n+1:ℕ):ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  have hi : (i.val:ℝ) + i.rev.val + 1 = ((n+1:ℕ):ℝ) := by
    exact_mod_cast (show i.val + i.rev.val + 1 = n+1 by rw [Fin.val_rev]; omega)
  have h₁ : 1-((i.val:ℝ)+3/4)/((n+1:ℕ):ℝ) = ((i.rev.val:ℝ)+1/4)/((n+1:ℕ):ℝ) := by
    field_simp; linarith
  have h₂ : 1-((i.val:ℝ)+1/4)/((n+1:ℕ):ℝ) = ((i.rev.val:ℝ)+3/4)/((n+1:ℕ):ℝ) := by
    field_simp; linarith
  unfold midSamples midMean midCell rev
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (hord i.val),
    intervalIntegral.integral_comp_sub_left,h₁,h₂,intervalIntegral.integral_of_le
      (hord i.rev.val),integral_Ioc_eq_integral_Ioo]

theorem dif_reflect (f : ℝ → ℝ) (i : Fin n) :
    dif n (rev f) i.rev = -dif n f i := by
  change midSamples n (rev f) i.rev.succ - midSamples n (rev f) i.rev.castSucc =
    -(midSamples n f i.succ - midSamples n f i.castSucc)
  have h₁ : i.rev.succ.rev = i.castSucc := by
    ext; simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]; omega
  have h₂ : i.rev.castSucc.rev = i.succ := by
    ext; simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]; omega
  rw [sample_reflect,sample_reflect,h₁,h₂,neg_sub]

private theorem dif_sub (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 1)) (hg : IntegrableOn g (Ioo 0 1)) :
    dif n (f-g) = dif n f - dif n g := by
  have h (i : Fin (n+1)) :
      midSamples n (f-g) i = midSamples n f i - midSamples n g i := by
    have hm := midCell_subset (by omega : 2 ≤ n+1) i.isLt
    unfold midSamples midMean
    simp only [Pi.sub_apply]
    rw [integral_sub (hf.mono_set hm) (hg.mono_set hm),smul_sub]
  ext i
  change midSamples n (f-g) i.succ - midSamples n (f-g) i.castSucc =
    (midSamples n f i.succ - midSamples n f i.castSucc) -
      (midSamples n g i.succ - midSamples n g i.castSucc)
  rw [h,h]
  ring

private theorem dif_bound (hn : 0 < n) {f g : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : f =ᵐ[dx 1] g)
    (hv : eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal r) :
    ‖dif n f‖ ≤ r := by
  rw [strengths_norm]
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  have h := (variation_means hn f).trans (iInf_le_of_le ⟨g,hf⟩ hv)
  simp only [Real.norm_eq_abs] at h
  exact h

/-- Actual finite shock records converging to the scalar gain in the
launch coordinates. Their entropy means are not extra input data. -/
def Records (γ C c b : ℝ) (w : Fin n → ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (Ioo 0 1) ∧ ∃ F : ℕ → ℝ → ℝ,
    (∀ k, IntegrableOn (F k) (Ioo 0 1)) ∧
    Tendsto (fun k => ∫ x in Ioo (0:ℝ) 1, ‖F k x - f x‖) atTop (𝓝 0) ∧
    ∀ k, Gain12.MainData n (F k) γ C c b w

def gainFactor (γ C : ℝ) := (1 + 18*shockCoeff γ)*C

theorem Records.bound {w : Fin n → ℝ} {f : ℝ → ℝ} (hn : 0 < n)
    (hg : 1 < γ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hs : C*√c ≤ 1/2)
    (hb : 0 < b) (hb' : b ≤ 1/4) (h : Records γ C c b w f) :
    ∑ i, |dif n f i - deriv (jump γ) b*w i| ≤ gainFactor γ C*c*b^3 := by
  obtain ⟨hf,F,hi,ht,hr⟩ := h
  have he (i : Fin n) : Gain12.changeAt n f i = dif n f i := by
    simp [Gain12.changeAt,dif,midSamples,midDelta,adjacent]
  simpa only [he,gainFactor] using Gain12.cubic_limit hn hg hC hc hs hb hb' hf hi ht hr

/-- Each pair passes through the intermediate entropy T i. The second
gain is measured in the reversed coordinate, including the reversal
of the numbering of its launch strengths. -/
structure Series (γ C c b : ℝ) (a : Strengths n) (j : ℕ)
    (S : ℕ → ℝ → ℝ) (T : Fin j → ℝ → ℝ) : Prop where
  start : IntegrableOn (S 0) (Ioo 0 1)
  stop : ∀ i : Fin j, IntegrableOn (S (i.val+1)) (Ioo 0 1)
  half : ∀ i, IntegrableOn (T i) (Ioo 0 1)
  plus : ∀ i, Records γ C c b (left a) (T i-S i.val)
  minus : ∀ i, Records γ C c b (right a) (rev (S (i.val+1)-T i))

def pulse (n : ℕ) (S : ℕ → ℝ → ℝ) (T : Fin j → ℝ → ℝ) (i : Fin j) :=
  dif n (T i-S i.val)
def counter (n : ℕ) (S : ℕ → ℝ → ℝ) (T : Fin j → ℝ → ℝ) (i : Fin j) :=
  dif n (rev (S (i.val+1)-T i))

variable {S : ℕ → ℝ → ℝ} {T : Fin j → ℝ → ℝ}

theorem Series.integrable (h : Series γ C c b a j S T) (k : ℕ) (hk : k ≤ j) :
    IntegrableOn (S k) (Ioo 0 1) := by
  cases k with
  | zero => exact h.start
  | succ k => exact h.stop ⟨k,hk⟩

theorem Series.telescoping (hn : 0 < n) (h : Series γ C c b a j S T) :
    ∑ i, Fixed12.signed (pulse n S T i) (counter n S T i) = dif n (S j) - dif n (S 0) := by
  have H (k : Fin j) : Fixed12.signed (pulse n S T k) (counter n S T k) =
      dif n (S (k.val+1))-dif n (S k.val) := by
    ext i
    change dif n (T k-S k.val) i - dif n (rev (S (k.val+1)-T k)) i.rev =
      dif n (S (k.val+1)) i - dif n (S k.val) i
    rw [dif_reflect,dif_sub hn (h.half k) (h.integrable k.val k.isLt.le),
      dif_sub hn (h.stop k) (h.half k)]
    change dif n (T k) i - dif n (S k.val) i - -(dif n (S (k.val+1)) i - dif n (T k) i) = _
    ring
  simp_rw [H]
  rw [Fin.sum_univ_eq_sum_range (fun k => dif n (S (k+1))-dif n (S k))]
  exact sum_range_sub (fun k => dif n (S k)) j

theorem Series.size (hn : 0 < n) (h : Series γ C c b a j S T)
    (hg : 1 < γ) (hC : 0 ≤ C) (hs : C*√c ≤ 1/2)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/4) (ha : ‖a‖ ≤ √c*b) :
    ‖∑ i, Fixed12.signed (pulse n S T i) (counter n S T i)‖ ≤
      (2*gainFactor γ C + 2*shockCoeff γ)*j*b^3 := by
  have hκ := shockCoeff_pos hg
  have hc₀ := hb.le.trans hbc
  have hb' := hbc.trans hc
  have hder := jump_deriv_bounds hg hb.le (by linarith)
  have hnn := (show 0 ≤ shockCoeff γ/4*b^2 by positivity).trans hder.1
  have h₁ : ‖a‖ ≤ b := ha.trans (mul_le_of_le_one_left hb.le
    (Real.sqrt_le_one.mpr (by linarith)))
  have h₂ : ‖deriv (jump γ) b • a‖ ≤ 2*shockCoeff γ*b^3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hnn]
    exact (mul_le_mul hder.2 h₁ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ _i : Fin j, (2*(gainFactor γ C*c*b^3) + 2*shockCoeff γ*b^3) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      have hp := (h.plus i).bound hn hg hC hc₀ hs hb hb'
      have hm := (h.minus i).bound hn hg hC hc₀ hs hb hb'
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add (Fixed12.pair_error (a := a) hp hm) h₂)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hg₀ : 0 ≤ gainFactor γ C := by unfold gainFactor; positivity
      have ht : gainFactor γ C*c ≤ gainFactor γ C :=
        mul_le_of_le_one_right hg₀ (by linarith)
      exact (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (pow_nonneg hb.le 3))
          (by norm_num : (0:ℝ) ≤ 2)) (2*shockCoeff γ*b^3)) (Nat.cast_nonneg j)).trans_eq
          (by ring)

def sal (γ : ℝ) (f : Profile) := fun x => entropy γ (f x)
def amp (γ : ℝ) (f : Profile) :=
  initialSize (soundPair γ (reference γ)) (soundPair γ ∘ f)
def ampNN (γ : ℝ) (f : Profile) :=
  eLpNorm (fun x => soundPair γ (f x) - soundPair γ (reference γ)) ∞ (dx 1) +
    tv 1 (soundPair γ ∘ f)
def size (γ : ℝ) (f : Profile) := initialSize (reference γ) f

/-- A single passage bound (4.7) on the unit interval. The first coordinate
is measured on the actual terminal slice. -/
structure Pass (γ D : ℝ) (f g : Profile) : Prop where
  acoustic : ampNN γ g ≤ ENNReal.ofReal (D*amp γ f*size γ f)
  increment : ∃ z, sal γ g - sal γ f =ᵐ[dx 1] z ∧
    eVariationOn z (Ioo 0 1) ≤ ENNReal.ofReal (D*amp γ f^3)

theorem horizontal {K : ℝ} (hg : 1 < γ) (hK : 1 ≤ K) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ U : Path, Near 1 (reference γ) ε (U 0) →
      IntervalTracking γ 1 (K*amp γ (U 0)) (K*size γ (U 0)) U (reference γ) →
      Pass γ D (U 0) (U 6) := by
  obtain ⟨ε,D,hε,hD,H⟩ := interval_passive hg hK
  refine ⟨ε,D,hε,hD,fun U hu ht => ?_⟩
  have h := H (by norm_num : (0:ℝ) < 1) (by norm_num) U
  rw [show windowPath 1 U = U by funext t x; simp [windowPath]] at h
  obtain ⟨_,_,_,hi,ha⟩ := h hu ht
  obtain ⟨z,hz,hv⟩ := hi 6 (by norm_num)
  refine ⟨?_,z,hz,(le_add_self).trans hv⟩
  rw [pair_norm γ (U 6) (reference γ)] at ha
  exact ha

theorem Pass.limit {f g : Profile} (h : Pass γ D f g) (hD : 0 ≤ D) :
    amp γ g ≤ D*amp γ f*size γ f := by
  have hv₀ : 0 ≤ size γ f := ENNReal.toReal_nonneg
  have ha₀ : 0 ≤ amp γ f := ENNReal.toReal_nonneg
  have hn : 0 ≤ D*amp γ f*size γ f := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.acoustic).trans_eq (ENNReal.toReal_ofReal hn)

theorem Pass.change {f g : Profile} (h : Pass γ D f g) (hD : 0 ≤ D) (hn : 0 < n)
    (hf : IntegrableOn (sal γ f) (Ioo 0 1)) (hg : IntegrableOn (sal γ g) (Ioo 0 1)) :
    ‖dif n (sal γ g) - dif n (sal γ f)‖ ≤ D*amp γ f^3 := by
  obtain ⟨z,hz,hv⟩ := h.increment
  have ha : 0 ≤ amp γ f := ENNReal.toReal_nonneg
  rw [← dif_sub hn hg hf]
  exact dif_bound hn (by positivity) hz hv

/-- Five passages (6.2). All intermediate amplitudes and entropy differences
are outputs of the induction, not assumptions on the final trace. -/
theorem five {F : ℕ → Profile} (hn : 0 < n) (hD : 0 ≤ D)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hcut : D*(c*b) ≤ 1)
    (h₀ : amp γ (F 0) ≤ D*b^2)
    (hv : ∀ k < 5, size γ (F k) ≤ c*b)
    (hi : ∀ k ≤ 5, IntegrableOn (sal γ (F k)) (Ioo 0 1))
    (hp : ∀ k < 5, Pass γ D (F k) (F (k+1))) :
    ampNN γ (F 5) ≤ ENNReal.ofReal (D^6*c^5*b^7) ∧
    ‖dif n (sal γ (F 5)) - dif n (sal γ (F 0))‖ ≤ 5*D^4*b^6 := by
  have H (k : ℕ) (hk : k ≤ 5) :
      amp γ (F k) ≤ (D*(c*b))^k * (D*b^2) ∧
      ‖dif n (sal γ (F k)) - dif n (sal γ (F 0))‖ ≤ (k:ℝ)*D^4*b^6 := by
    induction k with
    | zero => simpa using h₀
    | succ k ih =>
      obtain ⟨ha,he⟩ := ih (by omega)
      have h₁ : 0 ≤ amp γ (F k) := ENNReal.toReal_nonneg
      have h₂ : amp γ (F k) ≤ D*b^2 :=
        ha.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hcut))
      have h := hp k hk
      constructor
      · calc
          _ ≤ D*amp γ (F k)*size γ (F k) := h.limit hD
          _ ≤ D*((D*(c*b))^k*(D*b^2))*(c*b) := by
            have h₃ : 0 ≤ size γ (F k) := ENNReal.toReal_nonneg
            gcongr
            exact hv k hk
          _ = _ := by rw [pow_succ]; ring
      · have h₃ := h.change hD hn (hi k (by omega)) (hi (k+1) hk)
        calc
          _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (dif n (sal γ (F k))) _
          _ ≤ D*(D*b^2)^3 + (k:ℝ)*D^4*b^6 :=
            add_le_add (h₃.trans (by gcongr)) he
          _ = _ := by push_cast; ring
  obtain ⟨h₁,h₂⟩ := H 5 le_rfl
  refine ⟨?_,by simpa using h₂⟩
  have hf : ampNN γ (F 5) ≠ ⊤ :=
    ((hp 4 (by decide)).acoustic.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hf]
  exact ENNReal.ofReal_le_ofReal (h₁.trans_eq (by ring))


/-- The tracking data at label 6 in the last passage are for the slant
trace itself, so the ordinary horizontal slice does not stand in for it. -/
def slices (γ b : ℝ) (k : ℕ) (U : Path) : Path :=
  fun t x => if k = 4 ∧ t = 6 then U (6+(1-x)/chi γ b) x else U t x

theorem Pass.replace {f g z : Profile} (h : Pass γ D f g) (he : SliceEq 1 g z) :
    Pass γ D f z := by
  have he' : SliceEq 1 (soundPair γ ∘ g) (soundPair γ ∘ z) := by
    unfold SliceEq at *
    filter_upwards [he] with x hx using congrArg (soundPair γ) hx
  have hs : ampNN γ g = ampNN γ z := by
    unfold ampNN
    rw [tv_slice_eq he', eLpNorm_congr_ae (g :=
      fun x => soundPair γ (z x) - soundPair γ (reference γ)) (by
        unfold SliceEq at he
        filter_upwards [he] with x hx
        rw [hx])]
  obtain ⟨w,hw,hv⟩ := h.increment
  refine ⟨hs.symm.trans_le h.acoustic,w,?_ ,hv⟩
  unfold SliceEq at he
  filter_upwards [he,hw] with x hx h'
  simpa only [Pi.sub_apply,sal,hx] using h'

structure Chain (γ K c b : ℝ) (F : ℕ → Profile) (U : ℕ → Path) : Prop where
  integrable : ∀ k ≤ 5, IntegrableOn (sal γ (F k)) (Ioo 0 1)
  small : ∀ k < 5, Near 1 (reference γ) (c*b) (F k)
  start : ∀ k < 5, U k 0 = F k
  finish : ∀ k < 5, SliceEq 1 (slices γ b k (U k) 6) (F (k+1))
  track : ∀ k < 5, IntervalTracking γ 1 (K*amp γ (F k)) (K*size γ (F k))
    (slices γ b k (U k)) (reference γ)

/-- Uniform constants for all five launches. The tracking premise includes
shock records on the fifth (slanted) graph. -/
theorem tracked {K : ℝ} (hg : 1 < γ) (hK : 1 ≤ K) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ {c b : ℝ} {F : ℕ → Profile} {U : ℕ → Path},
      c*b ≤ ε → Chain γ K c b F U → ∀ k < 5, Pass γ D (F k) (F (k+1)) := by
  obtain ⟨ε,D,hε,hD,H⟩ := horizontal hg hK
  refine ⟨ε,D,hε,hD,?_⟩
  intro c b F U he h k hk
  have h₀ : slices γ b k (U k) 0 = F k := by
    rw [← h.start k hk]; funext x; simp [slices]
  have hn := h.small k hk
  have hp := H (slices γ b k (U k))
  rw [h₀] at hp
  exact (hp ⟨hn.1,hn.2.trans (ENNReal.ofReal_le_ofReal he)⟩ (h.track k hk)).replace (h.finish k hk)

def incoming (γ : ℝ) (f : Profile) (x : ℝ) := (log (pressure γ (f x)),f x 1)

theorem trace_var (γ : ℝ) (f : Profile) :
    (⨅ g : {g : ℝ → ℝ × ℝ // incoming γ f =ᵐ[dx 1] g}, eVariationOn g.val (Ioo 0 1)) ≤
      ampNN γ f := by
  refine le_trans ?_ le_add_self
  unfold tv
  apply le_iInf
  rintro ⟨g,hg⟩
  let P := fun u : State => (u 0,u 1)
  have hp : LipschitzWith 1 P := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,Prod.norm_def]
    exact max_le (PiLp.norm_apply_le (u-v) 0) (PiLp.norm_apply_le (u-v) 1)
  have he : incoming γ f =ᵐ[dx 1] P ∘ g := by
    unfold SliceEq at hg
    filter_upwards [hg] with x hx using congrArg P hx
  refine (iInf_le (fun r : {r : ℝ → ℝ × ℝ // incoming γ f =ᵐ[dx 1] r} =>
      eVariationOn r.val (Ioo 0 1)) ⟨P ∘ g,he⟩).trans ?_
  simpa only [ENNReal.coe_one,one_mul] using
    hp.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ g (Ioo 0 1))


/-- A globally continuous extension of the compressive branch of (6.3).
The maximum is inactive on the physical range proved below. -/
def drive (γ b q s : ℝ) :=
  log (max 1 (((chi γ b/acousticC γ q s)^2-alpha γ)/(1-alpha γ)))

theorem drive_spec {q s : ℝ} (hg : 1 < γ) (hb : 0 < b)
    (h : |log (acousticC γ q s)| ≤ b/8) :
    let d := drive γ b q s
    d ∈ Icc (b/2) (2*b) ∧ acousticC γ q s*chi γ d = chi γ b ∧
      |d-b| ≤ 4*|log (acousticC γ q s)| := by
  obtain ⟨d,he,h₁,h₂,h₃,_⟩ := incident_strength hg hb h
  have hc : chi γ b / acousticC γ q s = chi γ d :=
    (div_eq_iff (acousticC_pos hg _ _).ne').mpr (by rw [mul_comm,he])
  have ha : 0 < 1-alpha γ := by linarith [(alpha_bounds hg).2]
  have hd : drive γ b q s = d := by
    unfold drive
    rw [hc,chi_sq hg,add_sub_cancel_left,mul_div_cancel_left₀ _ ha.ne',
      max_eq_right (Real.one_le_exp_iff.mpr (by linarith)),log_exp]
  dsimp only
  rw [hd]
  exact ⟨⟨h₂,by linarith⟩,he,h₁⟩

def output (γ b : ℝ) (u : Fin (n+1) → ℝ × ℝ) (s : CellMeans n) : CellMeans n :=
  fun i => s i + jump γ (drive γ b (u i).1 (s i))

theorem continuous_output {X : Type*} [TopologicalSpace X] (hg : 1 < γ) (b : ℝ)
    {u : X → Fin (n+1) → ℝ × ℝ} {s : X → CellMeans n}
    (hu : Continuous u) (hs : Continuous s) :
    Continuous (fun x => output γ b (u x) (s x)) := by
  apply continuous_pi
  intro i
  have hq := ((continuous_apply i).comp hu).fst
  have he := (continuous_apply i).comp hs
  have ha : Continuous (fun x => acousticC γ (u x i).1 (s x i)) := by
    unfold acousticC cOut
    apply Continuous.mul continuous_const
    apply Continuous.rexp
    exact (continuous_const.mul (continuous_const.add hq)).sub (he.div_const _)
  have hj : Continuous (jump γ) := continuous_iff_continuousAt.mpr fun d =>
    (jump_deriv hg d).continuousAt
  apply he.add
  apply hj.comp (f := fun x => drive γ b (u x i).1 (s x i))
  unfold drive
  apply Continuous.log
  · exact continuous_const.max ((((continuous_const.div ha fun x =>
      (acousticC_pos hg _ _).ne').pow 2).sub continuous_const).div_const _)
  · exact fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

variable {u : Fin (n+1) → ℝ × ℝ} {s : CellMeans n}

theorem correction (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1/4)
    (hχ : ∀ i, |log (acousticC γ (u i).1 (s i))| ≤ b/8) :
    ‖adjacent (output γ b u s) - adjacent s‖ ≤
      32*shockCoeff γ*b^2*((∑ i, ‖meanJumps u i‖) + ‖adjacent s‖) := by
  let d := fun i => drive γ b (u i).1 (s i)
  have hd (i) : d i ∈ Icc 0 (2*b) ∧ acousticC γ (u i).1 (s i)*chi γ (d i) = chi γ b := by
    obtain ⟨⟨h₁,h₂⟩,h₃,_⟩ := drive_spec hg hb (hχ i)
    exact ⟨⟨by linarith,h₂⟩,h₃⟩
  have hκ := shockCoeff_pos hg
  have ha := alpha_bounds hg
  rw [strengths_norm,strengths_norm,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := incident_gain_lip hg hb' (hd i.succ).1 (hd i.castSucc).1
    (hd i.succ).2 (hd i.castSucc).2
  change |s i.succ + jump γ (d i.succ) - (s i.castSucc + jump γ (d i.castSucc)) -
    (s i.succ - s i.castSucc)| ≤ _
  rw [show s i.succ + jump γ (d i.succ) - (s i.castSucc + jump γ (d i.castSucc)) -
    (s i.succ - s i.castSucc) = jump γ (d i.succ) - jump γ (d i.castSucc) by ring]
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1])).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_fst_le (meanJumps u i)
  · exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [alpha_add_beta hg,ha.1])

theorem trial_amp {f : Profile} {U : Path} (ht : TrialBounds γ b D f U) :
    ampNN γ (fun x => U 6 (x+3)) ≤ ENNReal.ofReal (D*b^2) := by
  have h := ht.2.2.2
  rw [pair_norm γ (fun x => U 6 (x+3)) (reference γ)] at h
  exact h


theorem initial {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ {ρ : ℝ} {f : Profile}, 0 < ρ → ρ ≤ ε →
      Near 1 p ρ f → ∃ g, sal γ f =ᵐ[dx 1] g ∧
        eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (D*ρ) := by
  obtain ⟨ε,D,hε,hD,H⟩ := initial_coordinates hg hp
  refine ⟨ε,D,hε,hD,?_⟩
  intro ρ f hρ hρ' hf
  obtain ⟨g,he,_,_,_,_,h⟩ := H hρ hρ' hf
  refine ⟨sal γ g,?_,h.2⟩
  unfold SliceEq at he
  filter_upwards [he] with x hx using congrArg (entropy γ) hx

theorem Pass.enlarge {f g : Profile} (h : Pass γ E f g) (hle : E ≤ D) : Pass γ D f g := by
  have hv : 0 ≤ size γ f := ENNReal.toReal_nonneg
  have ha : 0 ≤ amp γ f := ENNReal.toReal_nonneg
  obtain ⟨z,hz,hz'⟩ := h.increment
  exact ⟨h.acoustic.trans (ENNReal.ofReal_le_ofReal (by gcongr)),z,hz,
    hz'.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

/-- The forward data on one trial. No total grid variation or aggregate
approximation error is prescribed. -/
def Forward (γ C D c b : ℝ) (j : ℕ) (a : Strengths n)
    (u : Fin (n+1) → ℝ × ℝ) (s : CellMeans n) : Prop :=
  ∃ (S : ℕ → ℝ → ℝ) (T : Fin j → ℝ → ℝ) (F : ℕ → Profile),
    Series γ C c b a j S T ∧
    (∃ g, S 0 =ᵐ[dx 1] g ∧ eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (D*c*j*b^3)) ∧
    S j = sal γ (F 0) ∧ ampNN γ (F 0) ≤ ENNReal.ofReal (D*b^2) ∧
    (∀ k < 5, Near 1 (reference γ) (c*b) (F k)) ∧
    (∀ k ≤ 5, IntegrableOn (sal γ (F k)) (Ioo 0 1)) ∧
    (∀ k < 5, Pass γ D (F k) (F (k+1))) ∧
    u = midSamples n (incoming γ (F 5)) ∧ s = midSamples n (sal γ (F 5))

/-- The constant D may be enlarged to cover the initial variation and
the outgoing acoustic estimate of the last train. -/
theorem prepare {K : ℝ} (hg : 1 < γ) (hK : 1 ≤ K) :
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧
    ∀ {C D c b : ℝ} {n j : ℕ} {a : Strengths n} {S : ℕ → ℝ → ℝ}
      {T : Fin j → ℝ → ℝ} {F : ℕ → Profile} {U : ℕ → Path},
      E ≤ D → c*b ≤ ε → Series γ C c b a j S T →
      (∃ g, S 0 =ᵐ[dx 1] g ∧ eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal (D*c*j*b^3)) →
      S j = sal γ (F 0) → ampNN γ (F 0) ≤ ENNReal.ofReal (D*b^2) →
      Chain γ K c b F U → Forward γ C D c b j a
        (midSamples n (incoming γ (F 5))) (midSamples n (sal γ (F 5))) := by
  obtain ⟨ε,E,hε,hE,H⟩ := tracked hg hK
  refine ⟨ε,E,hε,hE,?_⟩
  intro C D c b n j a S T F U hle hcut h hi he ha ht
  exact ⟨S,T,F,h,hi,he,ha,ht.small,ht.integrable,
    fun k hk => (H hcut ht k hk).enlarge hle,rfl,rfl⟩

def passFactor (D : ℝ) := D+5*D^4
def totalFactor (γ C D : ℝ) := D^6 + passFactor D + (2*gainFactor γ C + 2*shockCoeff γ)
def errorFactor (γ C D : ℝ) := max (gainFactor γ C) (passFactor D+32*shockCoeff γ)
def traceSize (u : Fin (n+1) → ℝ × ℝ) (s : CellMeans n) :=
  (∑ i, ‖meanJumps u i‖) + ‖adjacent s‖

theorem Forward.estimates (hn : 0 < n) (hj : 0 < j) (hg : 1 < γ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : C*√c ≤ 1/2)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/4) (hcut : D*(c*b) ≤ 1)
    (ha : ‖a‖ ≤ √c*b) (hf : Forward γ C D c b j a u s) :
    (∑ i, ‖meanJumps u i‖) ≤ D^6*c^5*b^7 ∧
    traceSize u s ≤ totalFactor γ C D*j*b^3 ∧
    ∃ p m : Fin j → Strengths n,
      (∀ t, (∑ i, |p t i - deriv (jump γ) b * max (a i) 0|) ≤ gainFactor γ C*c*b^3) ∧
      (∀ t, (∑ i : Fin n, |m t i - deriv (jump γ) b * max (-a i.rev) 0|) ≤
        gainFactor γ C*c*b^3) ∧
      ‖adjacent s - ∑ i, Fixed12.signed (p i) (m i)‖ ≤ passFactor D*c*j*b^3 := by
  obtain ⟨S,T,F,h,⟨g,hg',hv⟩,hend,h₀,hv',hi,hp,hu,he⟩ := hf
  have hc₀ := hb.le.trans hbc
  have hc₁ : c ≤ 1 := by linarith
  have hb₁ := hbc.trans hc₁
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : amp γ (F 0) ≤ D*b^2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₀).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have h₂ (k) (hk : k < 5) : size γ (F k) ≤ c*b :=
    (exact_initial_size (by positivity) (hv' k hk)).2.1
  obtain ⟨hv₅,he₅⟩ := five hn hD hb.le hc₀ hcut h₁ h₂ hi hp
  have ht : (∑ i, ‖meanJumps u i‖) ≤ D^6*c^5*b^7 := by
    rw [hu]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((variation_means hn _).trans ((trace_var _ _).trans hv₅))
  have hinit := dif_bound hn (by positivity : 0 ≤ D*c*j*b^3) hg' hv
  have hb₃ : b^3 ≤ c*j := by
    calc
      _ = b^2*b := by ring
      _ ≤ b := mul_le_of_le_one_left hb.le (pow_le_one₀ hb.le hb₁)
      _ ≤ c*j := hbc.trans (le_mul_of_one_le_right hc₀ hj₁)
  let J := ∑ i, Fixed12.signed (pulse n S T i) (counter n S T i)
  have herr : ‖adjacent s - J‖ ≤ passFactor D*c*j*b^3 := by
    rw [he,show J = _ from h.telescoping hn,hend,sub_sub_eq_add_sub,
      add_sub_right_comm]
    change ‖dif n (sal γ (F 5)) - dif n (sal γ (F 0)) + dif n (S 0)‖ ≤ _
    calc
      _ ≤ 5*D^4*b^6 + D*c*j*b^3 := (norm_add_le _ _).trans (add_le_add he₅ hinit)
      _ = 5*D^4*b^3*b^3 + D*c*j*b^3 := by ring
      _ ≤ 5*D^4*b^3*(c*j) + D*c*j*b^3 := by gcongr
      _ = _ := by unfold passFactor; ring
  refine ⟨ht,?_,pulse n S T,counter n S T,
    fun t => (h.plus t).bound hn hg hC hc₀ hs hb (hbc.trans hc),
    fun t => (h.minus t).bound hn hg hC hc₀ hs hb (hbc.trans hc),herr⟩
  have h₄ : c^5*b^4 ≤ (j:ℝ) :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc₀ hc₁)).trans
      ((pow_le_one₀ hb.le hb₁).trans hj₁)
  have h₅ : 0 ≤ passFactor D := by unfold passFactor; positivity
  have hJ := h.size hn hg hC hs hb hbc hc ha
  unfold traceSize
  calc
    _ ≤ D^6*c^5*b^7 + (passFactor D*c*j*b^3 + (2*gainFactor γ C+2*shockCoeff γ)*j*b^3) :=
      add_le_add ht ((norm_le_norm_sub_add _ J).trans (add_le_add herr hJ))
    _ = D^6*(c^5*b^4)*b^3 + (passFactor D*c*j*b^3 + (2*gainFactor γ C+2*shockCoeff γ)*j*b^3) :=
      by ring
    _ ≤ D^6*j*b^3 + (passFactor D*1*j*b^3 + (2*gainFactor γ C+2*shockCoeff γ)*j*b^3) := by
      gcongr
    _ = _ := by unfold totalFactor; ring


theorem Forward.error (hn : 0 < n) (hj : 0 < j) (hg : 1 < γ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : C*√c ≤ 1/2)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/4) (hcut : D*(c*b) ≤ 1)
    (ha : ‖a‖ ≤ √c*b) (hf : Forward γ C D c b j a u s)
    (hχ : ∀ i, |log (acousticC γ (u i).1 (s i))| ≤ b/8)
    (hR : errorFactor γ C D ≤ R) :
    ∃ (p m : Fin j → Strengths n) (W : ℝ), W ≤ totalFactor γ C D*j*b^3 ∧
      (∀ t, (∑ i, |p t i - deriv (jump γ) b * max (a i) 0|) ≤ R*c*b^3) ∧
      (∀ t, (∑ i : Fin n, |m t i - deriv (jump γ) b * max (-a i.rev) 0|) ≤ R*c*b^3) ∧
      ‖adjacent (output γ b u s) - ∑ i, Fixed12.signed (p i) (m i)‖ ≤
        R*(c*j*b^3+b^2*W) := by
  have hc₀ := hb.le.trans hbc
  have hκ := shockCoeff_pos hg
  obtain ⟨_,ht,p,m,hp,hm,he⟩ := hf.estimates hn hj hg hC hD hs hb hbc hc hcut ha
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hR
  have h₃ : passFactor D ≤ R := by linarith
  have h₄ : 32*shockCoeff γ ≤ R := by
    have : 0 ≤ passFactor D := by unfold passFactor; positivity
    linarith
  have h₅ : gainFactor γ C*c*b^3 ≤ R*c*b^3 := by gcongr
  refine ⟨p,m,traceSize u s,ht,fun t => (hp t).trans h₅,fun t => (hm t).trans h₅,?_⟩
  have hc' := correction hg hb (hbc.trans hc) hχ
  have ht' : 0 ≤ traceSize u s := by unfold traceSize; positivity
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (adjacent s) _
    _ ≤ 32*shockCoeff γ*b^2*traceSize u s + passFactor D*c*j*b^3 := add_le_add hc' he
    _ ≤ R*b^2*traceSize u s + R*c*j*b^3 := by gcongr
    _ = _ := by ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {k : ℕ}

/-- (6.7)–(6.8). The trial hypotheses now concern actual pulse records and
one-pass bounds only. In particular neither a signed sum approximating the
grid nor continuity of the transmitted entropy is an input. -/
theorem match_series (hK : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty)
    (hn : 0 < n) (hk : 0 < k) (hj : 0 < j) (hg : 1 < γ)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/4)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hs : C*√c ≤ 1/2) (hd : D*(c*b) ≤ 1)
    (hR : errorFactor γ C D ≤ R)
    (hcut : (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4)
    (u : trialDomain n (√c*b) K → Fin (n+1) → ℝ × ℝ)
    (s star : trialDomain n (√c*b) K → CellMeans n)
    (move : trialDomain n (√c*b) K → K)
    (hu : Continuous u) (hst : Continuous s) (hstar : Continuous star) (hm : Continuous move)
    (hf : ∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
      Forward γ C D c b j x.val.1 (u x) (s x) ∧
      ∀ i, |log (acousticC γ (u x i).1 (s x i))| ≤ b/8)
    (hr : ∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
      ∃ S : ℝ → ℝ, star x = midSamples n S ∧ Differentiable ℝ S ∧ Antitone S ∧
        eVariationOn S univ ≤ ENNReal.ofReal (R*b^6) ∧
        ∀ r : Fin (10*(n+1)*k), ∀ z ∈ meshCell n k r.val, z ∈ Set.Ioo 0 1 →
          meshWeights k c b (meanJumps (u x)) r / meshWidth n k ≤ -deriv S z) :
    ∃ x, move x = (⟨x.val.2,x.property.2⟩ : K) ∧
      (∑ i, ‖meanJumps (u x) i‖) ≤ D^6*c^5*b^7 ∧
      ∃ d : CellMeans n, (∀ i, d i ∈ Icc (b/2) (2*b) ∧
        acousticC γ (u x i).1 (s x i)*chi γ (d i) = chi γ b ∧
        |d i-b| ≤ 4*|log (acousticC γ (u x i).1 (s x i))|) ∧
      let out : CellMeans n := fun i => s x i + jump γ (d i)
      adjacent (star x) = adjacent out ∧
      (∃ z : ℝ, ∀ i, star x i = out i + z) ∧
      ‖adjacent out‖ ≤ R*b^6 ∧
      ∀ i, ‖meanJumps (u x) i‖ / (c*b) ≤ -adjacent out i := by
  have hκ := shockCoeff_pos hg
  have ht : 0 ≤ totalFactor γ C D := by unfold totalFactor passFactor gainFactor; positivity
  have hR₀ : 0 ≤ R :=
    (show 0 ≤ gainFactor γ C by unfold gainFactor; positivity).trans ((max_le_iff.mp hR).1)
  have ha (x : trialDomain n (√c*b) K) : ‖x.val.1‖ ≤ √c*b := by
    simpa only [mem_closedBall,dist_zero_right] using x.property.1
  obtain ⟨x,hx,he⟩ := Fixed12.match_grid hK hv hne hn hk hj hg hb hbc (by linarith)
    hR₀ ht hcut u (fun y => output γ b (u y) (s y)) star move (continuous_output hg b hu hst)
    hstar hm (fun y hy => (hf y hy).1.error hn hj hg hC hD hs hb hbc hc hd (ha y)
      (hf y hy).2 hR) hr
  refine ⟨x,hx,((hf x hx).1.estimates hn hj hg hC hD hs hb hbc hc hd (ha x)).1,
    fun i => drive γ b (u x i).1 (s x i),fun i => drive_spec hg hb ((hf x hx).2 i),he⟩


/-- For a small physical incoming state the speed test on every middle
cell is automatic, including cells meeting the endpoints. -/
theorem speed_test (hg : 1 < γ) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
    ∀ {n : ℕ} {ρ : ℝ} {f : Profile}, 0 < n → 0 < ρ → ρ ≤ ε →
      Near 1 (reference γ) ρ f → ∀ i : Fin (n+1),
      |(midSamples n (incoming γ f) i).1| ≤ A*ρ ∧
      |log (acousticC γ (midSamples n (incoming γ f) i).1
        (midSamples n (sal γ f) i))| ≤ 2*A*ρ := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ε,A,hε,hA,H⟩ := initial_coordinates hg hp
  refine ⟨ε,A,hε,hA,?_⟩
  intro n ρ f hn hρ hρ' hf i
  obtain ⟨g,he,_,_,hq,hv,hs⟩ := H hρ hρ' hf
  have hN : 2 ≤ n+1 := by omega
  have hmean {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (F : State → X) : midSamples n (F ∘ f) i = midSamples n (F ∘ g) i := by
    unfold midSamples midMean
    congr 1
    apply integral_congr_ae
    have hfg : f =ᵐ[volume.restrict (midCell (n+1) i.val)] g :=
      ae_mono (Measure.restrict_mono_set volume (midCell_subset hN i.isLt)) he
    filter_upwards [hfg] with x hx using congrArg F hx
  rw [show midSamples n (incoming γ f) i = midSamples n (incoming γ g) i from
      hmean (fun z => (log (pressure γ z),z 1)),
    show midSamples n (sal γ f) i = midSamples n (sal γ g) i from hmean (entropy γ)]
  have h₀ : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have hq₀ : |(midSamples n (incoming γ g) i).1| ≤ A*ρ := by
    rw [← Real.norm_eq_abs]
    refine (norm_fst_le _).trans (midMean_norm_bound hN i.isLt (fun x hx => ?_))
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by simpa [incoming,h₀] using hq.1 x hx)
      (by simpa only [incoming,show reference γ 1 = 0 from rfl,sub_zero] using hv.1 x hx)
  have hs₀ : |midSamples n (sal γ g) i - entropy γ (reference γ)| ≤ A*ρ := by
    rw [← Real.norm_eq_abs]
    exact midMean_dist_bound hN i.isLt (hs.2.trans_lt ENNReal.ofReal_lt_top).ne
      (fun x hx => by simpa [sal] using hs.1 x hx)
  refine ⟨hq₀,?_⟩
  have ha := alpha_bounds hg
  have ht := beta_pos hg
  have hr := acousticC_reference hg
  rw [h₀,log_one] at hr
  have hz (q s : ℝ) : log (acousticC γ q s) =
      (1-alpha γ)*q - beta γ*(s - entropy γ (reference γ)) := by
    have he' := congrArg log hr
    have hγ := sqrt_pos.mpr (zero_lt_one.trans hg)
    rw [acousticC,cOut,log_mul hγ.ne' (exp_pos _).ne',log_exp,log_one] at he'
    rw [acousticC,cOut,log_mul hγ.ne' (exp_pos _).ne',log_exp,beta]
    simp only [div_eq_mul_inv] at he' ⊢
    linarith only [he']
  rw [hz]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (by linarith [ha.2] : 0 < 1-alpha γ)]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1])).trans hq₀)
    ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1,alpha_add_beta hg])).trans
      hs₀)).trans_eq (by ring)


/-- Assemble any finite number of signed pairs from the two individual
launch solvers. The predicates may depend on the launch count and carry
the physical state budget at each restart. -/
theorem iterate_pairs {Good Half : ℕ → Profile → Prop} {f : Profile}
    (h₀ : Good 0 f) (hi : IntegrableOn (sal γ f) (Ioo 0 1))
    (hp : ∀ k < j, ∀ g, Good k g → ∃ m, Half k m ∧
      IntegrableOn (sal γ m) (Ioo 0 1) ∧ Records γ C c b (left a) (sal γ m-sal γ g))
    (hm : ∀ k < j, ∀ m, Half k m → ∃ g, Good (k+1) g ∧
      IntegrableOn (sal γ g) (Ioo 0 1) ∧ Records γ C c b (right a) (rev (sal γ g-sal γ m))) :
    ∃ (F : ℕ → Profile) (M : Fin j → Profile),
      F 0 = f ∧ (∀ k ≤ j, Good k (F k)) ∧ (∀ i, Half i.val (M i)) ∧
      Series γ C c b a j (fun k => sal γ (F k)) (fun i => sal γ (M i)) := by
  classical
  have hstep (k : ℕ) (g : Profile) : ∃ m z : Profile, k < j → Good k g →
      Half k m ∧ Good (k+1) z ∧ IntegrableOn (sal γ m) (Ioo 0 1) ∧
      IntegrableOn (sal γ z) (Ioo 0 1) ∧ Records γ C c b (left a) (sal γ m-sal γ g) ∧
      Records γ C c b (right a) (rev (sal γ z-sal γ m)) := by
    by_cases h : k < j ∧ Good k g
    · obtain ⟨m,ht,hi',h₁⟩ := hp k h.1 g h.2
      obtain ⟨z,hz,hz',h₂⟩ := hm k h.1 m ht
      exact ⟨m,z,fun _ _ => ⟨ht,hz,hi',hz',h₁,h₂⟩⟩
    exact ⟨g,g,fun hk hg => False.elim (h ⟨hk,hg⟩)⟩
  choose M H hH using hstep
  let F : ℕ → Profile := Nat.rec f H
  have hgood (k : ℕ) (hk : k ≤ j) : Good k (F k) := by
    induction k with
    | zero => exact h₀
    | succ k ih => exact (hH k (F k) hk (ih (by omega))).2.1
  have hr (i : Fin j) := hH i.val (F i.val) i.isLt (hgood i.val i.isLt.le)
  exact ⟨F,fun i => M i.val (F i.val),rfl,hgood,fun i => (hr i).1,
    hi,fun i => (hr i).2.2.2.1,fun i => (hr i).2.2.1,fun i => (hr i).2.2.2.2.1,
    fun i => (hr i).2.2.2.2.2⟩

end Glass.New12.Trains

#print axioms Glass.New12.Trains.iterate_pairs
#print axioms Glass.New12.Trains.prepare
#print axioms Glass.New12.Trains.five
#print axioms Glass.New12.Trains.speed_test
#print axioms Glass.New12.Trains.match_series

