import Next.MeetingOrder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
§5, the marking argument preceding (5.7). Both populations consist of
portions, with fixed masses. The shock portions are the survivors through
the terminal time. A fan portion counts only while alive. The observation
index may include all interior times of all flights, on all refinements
sharing this population. Ties between shock positions are allowed.
-/
open Finset
namespace Glass.Forward12

variable {ι κ τ : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]

/-- Shocks can merge. A fan and a shock that both survive cannot
reverse strict spatial order. This condition concerns only active times. -/
def Ordered (p : τ → ι → ℝ) (y : τ → κ → ℝ) (A : τ → Finset κ) : Prop :=
  (∀ t, Monotone (p t)) ∧
  ∀ i j t u, j ∈ A t → j ∈ A u → y t j < p t i → y u j ≤ p u i

def RightGood (m : ι → ℝ) (w : κ → ℝ) (p : τ → ι → ℝ)
    (y : τ → κ → ℝ) (A : τ → Finset κ) (i : ι) : Prop :=
  ∀ t x, p t i ≤ x →
    8 * (∑ j ∈ (A t).filter (fun j => p t i < y t j ∧ y t j ≤ x), w j) ≤
      ∑ k ∈ univ.filter (fun k => p t i ≤ p t k ∧ p t k ≤ x), m k

omit [Fintype κ] in
private theorem right_charge (m : ι → ℝ) (w : κ → ℝ) (p : τ → ι → ℝ)
    (y : τ → κ → ℝ) (A : τ → Finset κ) (hm : ∀ i, 0 ≤ m i) (hw : ∀ j, 0 ≤ w j)
    (ho : Ordered p y A) (B : Finset ι)
    (hb : ∀ i ∈ B, ¬ RightGood m w p y A i)
    (W : Finset κ) (hW : ∀ i ∈ B, ∀ t, ∀ j ∈ A t, p t i < y t j → j ∈ W) :
    (∑ i ∈ B, m i) ≤ 8 * ∑ j ∈ W, w j := by
  classical
  induction B using Finset.strongInductionOn generalizing W
  rename_i B ih
  rcases B.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty]
    exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => hw j)
  obtain ⟨i,hi,hmin⟩ := B.exists_min_image id hne
  have h := hb i hi
  unfold RightGood at h
  push Not at h
  obtain ⟨t,x,hx,hbad⟩ := h
  let I := univ.filter (fun k => p t i ≤ p t k ∧ p t k ≤ x)
  let J := (A t).filter (fun j => p t i < y t j ∧ y t j ≤ x)
  have hI : i ∈ I := mem_filter.mpr ⟨mem_univ i,le_rfl,hx⟩
  have hJ : J ⊆ W := by
    intro j hj
    obtain ⟨ha,hg,_⟩ := mem_filter.mp hj
    exact hW i hi t j ha hg
  have hsub : B \ I ⊂ B := by
    refine ⟨sdiff_subset,fun h' => ?_⟩
    exact (mem_sdiff.mp (h' hi)).2 hI
  have hrest : (∑ k ∈ B \ I, m k) ≤ 8 * ∑ j ∈ W \ J, w j := by
    refine ih _ hsub (fun k hk => hb k (mem_sdiff.mp hk).1) _ ?_
    intro k hk u j hj hkj
    obtain ⟨hkB,hkI⟩ := mem_sdiff.mp hk
    refine mem_sdiff.mpr ⟨hW k hkB u j hj hkj,?_⟩
    intro hjJ
    obtain ⟨hjA,_,hjy⟩ := mem_filter.mp hjJ
    have hlt : x < p t k := lt_of_not_ge fun he =>
      hkI (mem_filter.mpr ⟨mem_univ _,ho.1 t (hmin k hkB),he⟩)
    exact hkj.not_ge (ho.2 k j t u hjA hj (hjy.trans_lt hlt))
  have hinside : (∑ k ∈ B ∩ I, m k) ≤ 8 * ∑ j ∈ J, w j :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun k _ _ => hm k)).trans hbad.le
  rw [sum_sdiff_eq_sub hJ] at hrest
  have heq := sum_inter_add_sum_sdiff B I m
  linarith only [hinside,hrest,heq]

theorem mark_right (m : ι → ℝ) (w : κ → ℝ) (p : τ → ι → ℝ)
    (y : τ → κ → ℝ) (A : τ → Finset κ) (hm : ∀ i, 0 ≤ m i) (hw : ∀ j, 0 ≤ w j)
    (ho : Ordered p y A) :
    ∃ B : Finset ι, (∑ i ∈ B, m i) ≤ 8 * (∑ j, w j) ∧
      ∀ i ∉ B, RightGood m w p y A i := by
  classical
  let B := univ.filter (fun i => ¬ RightGood m w p y A i)
  exact ⟨B,right_charge m w p y A hm hw ho B (fun i hi => (mem_filter.mp hi).2)
    univ (fun _ _ _ _ _ _ => mem_univ _),fun i hi => by simpa [B] using hi⟩

def LeftGood (m : ι → ℝ) (w : κ → ℝ) (p : τ → ι → ℝ)
    (y : τ → κ → ℝ) (A : τ → Finset κ) (i : ι) : Prop :=
  ∀ t x, x ≤ p t i →
    8 * (∑ j ∈ (A t).filter (fun j => x ≤ y t j ∧ y t j < p t i), w j) ≤
      ∑ k ∈ univ.filter (fun k => x ≤ p t k ∧ p t k ≤ p t i), m k

/-- One exceptional set works at every time and every distance,
and its mass is charged to births, not to the number of flights. -/
theorem mark_survivors (m : ι → ℝ) (w : κ → ℝ) (p : τ → ι → ℝ)
    (y : τ → κ → ℝ) (A : τ → Finset κ) (hm : ∀ i, 0 ≤ m i) (hw : ∀ j, 0 ≤ w j)
    (ho : Ordered p y A) :
    ∃ B : Finset ι, (∑ i ∈ B, m i) ≤ 16 * (∑ j, w j) ∧
      ∀ i ∉ B, RightGood m w p y A i ∧ LeftGood m w p y A i := by
  have hr : Ordered (fun t (i : ιᵒᵈ) => -p t i) (fun t j => -y t j) A := by
    constructor
    · intro t i k hik
      exact neg_le_neg (show p t k ≤ p t i from ho.1 t hik)
    intro i j t u ht hu h
    simp only [neg_lt_neg_iff,neg_le_neg_iff] at h ⊢
    exact le_of_not_gt fun he => h.not_ge (ho.2 i j u t hu ht he)
  obtain ⟨B,hB,hb⟩ := mark_right m w p y A hm hw ho
  obtain ⟨C,hC,hc⟩ := mark_right (ι := ιᵒᵈ) m w _ _ A hm hw hr
  change Finset ι at C
  refine ⟨B ∪ C,?_,?_⟩
  · have hnn : 0 ≤ ∑ i ∈ B ∩ C, m i := sum_nonneg fun i _ => hm i
    have hu : (∑ i ∈ B ∪ C, m i) + (∑ i ∈ B ∩ C, m i) = (∑ i ∈ B, m i) + (∑ i ∈ C, m i) := sum_union_inter
    change (∑ i ∈ C, m i) ≤ 8 * (∑ j, w j) at hC
    linarith only [hB,hC,hnn,hu]
  intro i hi
  refine ⟨hb i (fun h => hi (mem_union_left _ h)),?_⟩
  intro t x hx
  have h := hc i (fun h => hi (mem_union_right _ h)) t (-x) (neg_le_neg hx)
  change 8 * (∑ j ∈ (A t).filter (fun j => -p t i < -y t j ∧ -y t j ≤ -x), w j) ≤
      ∑ k ∈ univ.filter (fun k => -p t i ≤ -p t k ∧ -p t k ≤ -x), m k at h
  simpa only [neg_le_neg_iff,neg_lt_neg_iff,and_comm] using h

open MeasureTheory Set Filter
open scoped NNReal

/-- Last exit at a positive distance; no estimate inside the averaging
window is used. In particular, initial ties need no speed comparison. -/
theorem last_exit {T ν : ℝ} {f E : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc 0 T)) (h0 : f 0 ≤ ν)
    (hi : IntegrableOn E (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ν < f t → deriv f t ≤ E t)
    (u : ℝ) (hu : u ∈ Icc 0 T) : f u ≤ ν + ∫ t in Icc 0 T, E t := by
  have hsub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc le_rfl hu.2
  have hc : IsCompact (Icc 0 u ∩ f ⁻¹' Iic ν) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      Set.inter_subset_left
  obtain ⟨s,hs,hmax⟩ := hc.exists_isMaxOn
    ⟨0,left_mem_Icc.mpr hu.1,h0⟩ continuousOn_id
  have hsu := hs.1.2
  have hsν : f s ≤ ν := hs.2
  have hsub' : Icc s u ⊆ Icc 0 T := Icc_subset_Icc hs.1.1 hu.2
  have hA := (hf.mono (show uIcc s u ⊆ Icc 0 T by rwa [uIcc_of_le hsu])).absolutelyContinuousOnInterval
  have hle : deriv f ≤ᵐ[volume.restrict (Icc s u)] E := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub' hd,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) s)] with t ht ht' hne
    exact ht' (lt_of_not_ge fun h => hne (le_antisymm
      (hmax (show t ∈ Icc 0 u ∩ f ⁻¹' Iic ν from ⟨⟨hs.1.1.trans ht.1,ht.2⟩,h⟩)) ht.1))
  have h := intervalIntegral.integral_mono_ae_restrict hsu hA.intervalIntegrable_deriv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hsu).mpr (hi.mono_set hsub')) hle
  rw [hA.integral_deriv_eq_sub,intervalIntegral.integral_of_le hsu,
    ← integral_Icc_eq_integral_Ioc] at h
  have hz := setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc hn)
    hsub'.eventuallyLE
  linarith only [h.trans hz,hsν]

/-- A transverse label spends at most four radii inside the tube.
A label can be inactive outside its own time domain. -/
theorem visit_time {r : ℝ} {V : Set ℝ} {z : ℝ → ℝ}
    (hr : 0 ≤ r) (hv : ∀ t ∈ V, |z t| ≤ r)
    (ht : ∀ s ∈ V, ∀ t ∈ V, |s-t| ≤ 2 * |z s - z t|) : volume.real V ≤ 4*r := by
  have h : volume V ≤ ENNReal.ofReal (4*r) := by
    refine (Real.volume_le_diam V).trans (Metric.ediam_le_of_forall_dist_le ?_)
    intro s hs t ht'
    rw [Real.dist_eq]
    have hst := (abs_sub _ _).trans (add_le_add (hv s hs) (hv t ht'))
    linarith only [hst,ht s hs t ht']
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    ENNReal.ofReal_ne_top).mpr h |>.trans_eq (ENNReal.toReal_ofReal (by positivity))

variable {α : Type*} [Fintype α]

noncomputable def load (V : α → Set ℝ) (w : α → ℝ) (t : ℝ) :=
  ∑ j, (V j).indicator (fun _ => w j) t

/-- Analytic part of (5.7). Here f is the absolute marker discrepancy,
z the signed distances to transverse labels, V their active visit sets,
and e an integrable approximation error. Weights include the Lipschitz
constant for the change in sound speed across each transverse label. -/
theorem marker_gap {T ν : ℝ} {f e : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc 0 T)) (h0 : f 0 ≤ ν) (hν : 0 ≤ ν)
    (he : IntegrableOn e (Icc 0 T)) (hen : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (z : α → ℝ → ℝ) (V : α → Set ℝ) (w : α → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 1/16)
    (hm : ∀ j, MeasurableSet (V j)) (hv : ∀ j, V j ⊆ Icc 0 T)
    (hr : ∀ j, ∀ t ∈ V j, |z j t| ≤ f t + ν)
    (ht : ∀ j, ∀ s ∈ V j, ∀ t ∈ V j, |s-t| ≤ 2 * |z j s - z j t|)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ν < f t → deriv f t ≤ e t + load V w t)
    (t : ℝ) (ht' : t ∈ Icc 0 T) :
    f t ≤ 2*ν + 2 * ∫ u in Icc 0 T, e u := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht'⟩ hf.continuousOn
  by_cases h : f u ≤ ν
  · exact (hmax ht').trans (h.trans (by
      have hi := setIntegral_nonneg (μ := volume) measurableSet_Icc hen
      linarith only [hν,hi]))
  have hpos : 0 ≤ f u + ν := by linarith only [hν,h]
  let g := fun j => (V j).indicator (fun _ => w j)
  have hi (j : α) (_ : j ∈ Finset.univ) : IntegrableOn (g j) (Icc 0 T) := by
    have ha : volume (V j) ≠ ⊤ := ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne
      (measure_mono (hv j))
    exact ((integrable_indicator_iff (hm j)).mpr (integrableOn_const ha)).integrableOn
  have hL : IntegrableOn (load V w) (Icc 0 T) := integrable_finsetSum _ hi
  have hbound : (∫ s in Icc 0 T, load V w s) ≤ (f u + ν)/4 := by
    unfold load
    rw [integral_finsetSum _ hi]
    calc
      _ ≤ ∑ j, 4*(f u + ν)*w j := by
        refine sum_le_sum fun j _ => ?_
        unfold g
        rw [setIntegral_indicator (hm j),Set.inter_eq_self_of_subset_right (hv j),
          setIntegral_const,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (visit_time hpos (fun s h' => (hr j s h').trans
            (add_le_add_left (hmax (hv j h')) _)) (ht j)) (hw j)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hs hpos]
  have hle := last_exit hf h0 (he.add hL) (fun s hs' =>
    add_nonneg (hen s hs') (sum_nonneg fun j _ =>
      Set.indicator_nonneg (fun _ _ => hw j) _)) hd u hu
  change f u ≤ ν + ∫ s in Icc 0 T, e s + load V w s at hle
  rw [integral_add he hL] at hle
  have hi' := setIntegral_nonneg (μ := volume) measurableSet_Icc hen
  exact (hmax ht').trans (by linarith only [hle,hbound,hν,hi'])

/-- Local bookkeeping at a fixed time. The rise is bounded by the
live fans. Only a quarter of the shock drop is available at an end
shock, cf. (4.3). The remainder R bounds transverse contributions. -/
def Slice (m : ι → ℝ) (w : κ → ℝ) (p : τ → ι → ℝ) (y : τ → κ → ℝ)
    (A : τ → Finset κ) (i : ι) (a : τ) (c : ℝ → ℝ) (v L R x : ℝ) : Prop :=
  (p a i < x →
    c x - v ≤ R +
      2*L*(∑ j ∈ (A a).filter (fun j => p a i < y a j ∧ y a j ≤ x), w j) -
      L*(∑ k ∈ Finset.univ.filter (fun k => p a i ≤ p a k ∧ p a k ≤ x), m k)/4) ∧
  (x < p a i →
    v - c x ≤ R +
      2*L*(∑ j ∈ (A a).filter (fun j => x ≤ y a j ∧ y a j < p a i), w j) -
      L*(∑ k ∈ Finset.univ.filter (fun k => x ≤ p a k ∧ p a k ≤ p a i), m k)/4)

omit [Fintype κ] [LinearOrder ι] in
theorem compare_average {m : ι → ℝ} {w : κ → ℝ} {p : τ → ι → ℝ}
    {y : τ → κ → ℝ} {A : τ → Finset κ} {i : ι}
    (hr : RightGood m w p y A i) (hl : LeftGood m w p y A i)
    {X Y c : ℝ → ℝ} {t ν v u e L R : ℝ} {a : τ}
    (hν : 0 < ν) (hL : 0 ≤ L) (hp : X t = p a i)
    (hx : HasDerivAt X v t) (hy : HasDerivAt Y u t)
    (hc : IntervalIntegrable c volume (Y t - ν) (Y t))
    (ha : |u - (∫ x in (Y t - ν)..Y t, c x)/ν| ≤ e)
    (hs : ∀ᵐ x ∂volume.restrict (Icc (Y t - ν) (Y t)), Slice m w p y A i a c v L R x)
    (hg : ν < |Y t - X t|) :
    deriv (fun s => |Y s - X s|) t ≤ e + R := by
  have hI : Y t - ν ≤ Y t := sub_le_self _ hν.le
  have hd : HasDerivAt (fun s => Y s - X s) (u-v) t := hy.sub hx
  rcases lt_abs.mp hg with h|h
  · have hpos := hν.trans h
    have h' : HasDerivAt (fun s => |Y s - X s|) (u-v) t := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hpos)] with s hs'
      exact abs_of_pos hs'
    rw [h'.deriv]
    have hu : c ≤ᵐ[volume.restrict (Icc (Y t - ν) (Y t))] (fun _ => v + R) := by
      filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with x hs' ht
      have hh : p a i < x := by linarith only [hp,h,ht.1]
      change c x ≤ v + R
      linarith only [hs'.1 hh,mul_le_mul_of_nonneg_left (hr a x hh.le) hL]
    have hb := intervalIntegral.integral_mono_ae_restrict hI hc intervalIntegrable_const hu
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,mul_comm] at hb
    linarith only [(div_le_iff₀ hν).mpr hb,(abs_le.mp ha).2]
  · have hneg : Y t - X t < 0 := by linarith only [hν,h]
    have h' : HasDerivAt (fun s => |Y s - X s|) (-(u-v)) t := by
      refine hd.neg.congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hneg)] with s hs'
      exact abs_of_neg hs'
    rw [h'.deriv]
    have hu : (fun _ => v - R) ≤ᵐ[volume.restrict (Icc (Y t - ν) (Y t))] c := by
      filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with x hs' ht
      have hh : x < p a i := by linarith only [hp,hneg,ht.2]
      change v - R ≤ c x
      linarith only [hs'.2 hh,mul_le_mul_of_nonneg_left (hl a x hh.le) hL]
    have hb := intervalIntegral.integral_mono_ae_restrict hI intervalIntegrable_const hc hu
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,mul_comm] at hb
    linarith only [(le_div_iff₀ hν).mpr hb,(abs_le.mp ha).1]

/-- (5.5)–(5.7), conditional on local flight data. One choice of bad
labels precedes the choice of any individual trajectory, time horizon
or averaging width. Thus the estimate also applies up to a stopping time. -/
theorem marked_tracking (m : ι → ℝ) (w : κ → ℝ) (p : τ → ι → ℝ)
    (y : τ → κ → ℝ) (A : τ → Finset κ) (hm : ∀ i, 0 ≤ m i) (hw : ∀ j, 0 ≤ w j)
    (ho : Ordered p y A) :
    ∃ B : Finset ι, (∑ i ∈ B, m i) ≤ 16 * (∑ j, w j) ∧
    ∀ i ∉ B, ∀ {β : Type} [Fintype β] {T ν : ℝ} {X Y e : ℝ → ℝ} {K : ℝ≥0}
      (z : β → ℝ → ℝ) (V : β → Set ℝ) (q : β → ℝ),
    0 < ν → LipschitzOnWith K (fun t => |Y t - X t|) (Icc 0 T) → Y 0 = X 0 →
    IntegrableOn e (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 ≤ e t) →
    (∀ j, 0 ≤ q j) → (∑ j, q j) ≤ 1/16 →
    (∀ j, MeasurableSet (V j)) → (∀ j, V j ⊆ Icc 0 T) →
    (∀ j, ∀ t ∈ V j, |z j t| ≤ |Y t - X t| + ν) →
    (∀ j, ∀ s ∈ V j, ∀ t ∈ V j, |s-t| ≤ 2 * |z j s - z j t|) →
    (∀ᵐ t ∂volume.restrict (Icc 0 T), ν < |Y t - X t| →
      ∃ (a : τ) (c : ℝ → ℝ) (v u L : ℝ), 0 ≤ L ∧ X t = p a i ∧
        HasDerivAt X v t ∧ HasDerivAt Y u t ∧
        IntervalIntegrable c volume (Y t - ν) (Y t) ∧
        |u - (∫ x in (Y t - ν)..Y t, c x)/ν| ≤ e t ∧
        ∀ᵐ x ∂volume.restrict (Icc (Y t - ν) (Y t)),
          Slice m w p y A i a c v L (load V q t) x) →
    ∀ t ∈ Icc 0 T, |Y t - X t| ≤ 2*ν + 2 * ∫ u in Icc 0 T, e u := by
  obtain ⟨B,hB,hb⟩ := mark_survivors m w p y A hm hw ho
  refine ⟨B,hB,?_⟩
  intro i hi β inst T ν X Y e K z V q hν hf h0 he hen hq hs hv hv' hr ht hd
  refine marker_gap hf (by simpa [h0] using hν.le) hν.le he hen z V q hq hs hv hv' hr ht ?_
  filter_upwards [hd] with t h
  intro hgap
  obtain ⟨a,c,v,u,L,hL,hp,hx,hy,hc,ha,hsl⟩ := h hgap
  exact compare_average (hb i hi).1 (hb i hi).2 hν hL hp hx hy hc ha hsl hgap

/-- The first stopping time is the earlier of actual absorption and
the prescribed meeting. Before absorption both closing speeds are at
least b. Either ordering therefore yields the same location estimate. -/
theorem absorption_location {T t₁ t₂ b D : ℝ} {M X Y : ℝ → ℝ}
    (hb : 0 < b) (ht : t₁ ∈ Icc 0 T) (hu : t₂ ∈ Icc 0 T)
    (hmain : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |M s - M t| ≤ 2*|s-t|)
    (hx : X t₁ = M t₁) (hy : Y t₂ = M t₂)
    (hcloseX : ∀ t ∈ Icc 0 t₁, b*(t₁-t) ≤ M t - X t)
    (hcloseY : ∀ t ∈ Icc 0 t₂, b*(t₂-t) ≤ M t - Y t)
    (hd : ∀ t ∈ Icc 0 (min t₁ t₂), |Y t-X t| ≤ D) :
    |t₁-t₂| ≤ D/b ∧ |X t₁ - Y t₂| ≤ 2*D/b := by
  have h : |t₁-t₂| ≤ D/b := by
    rw [le_div_iff₀ hb,mul_comm]
    have h' := abs_le.mp (hd _ (right_mem_Icc.mpr (le_min ht.1 hu.1)))
    rcases le_total t₁ t₂ with h|h
    · rw [min_eq_left h,hx] at h'
      rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      linarith only [h'.1,hcloseY t₁ ⟨ht.1,h⟩]
    · rw [min_eq_right h,hy] at h'
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hcloseX t₂ ⟨hu.1,h⟩).trans h'.2
  refine ⟨h,?_⟩
  rw [hx,hy,mul_div_assoc]
  exact (hmain t₁ ht t₂ hu).trans (mul_le_mul_of_nonneg_left h zero_le_two)

section History
variable {β : Type*} {N : ℕ} {L R : ℕ → Finset β}

/-- Same-family order follows from the local event rules, including
a possible merger at an event strictly between the observations. -/
theorem same_family_order (H : MeetingOrder β N L R) {i j : β}
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N)
    (hbi : H.born i ≤ s) (hbj : H.born j ≤ s)
    (hdi : t < H.died i) (hdj : t < H.died j)
    (he : H.family i = H.family j) (hp : H.pos s i ≤ H.pos s j) :
    H.pos t i ≤ H.pos t j := by
  induction t,hst using Nat.le_induction with
  | base => exact hp
  | succ n hn ih =>
    have h := ih (by omega) (by omega) (by omega)
    rcases h.eq_or_lt with h|h
    · exact (H.noSplit n ht i j (hbi.trans hn) (hbj.trans hn) hdi hdj h).le
    by_contra! hr
    obtain ⟨hi,hj⟩ := H.flip n ht i j (hbi.trans hn) (hbj.trans hn) hdi hdj h hr
    exact hr.ne ((H.outgoing n ht i hi j hj hdi hdj).2 he).symm

omit [Fintype ι] [Fintype κ] in
/-- Arbitrarily many observation times per flight. Only the initial
survivors must be enumerated in order. Fans can be born and die during
the run. Physical coordinates need only be monotone on live labels. -/
theorem ordered_of_meetings (H : MeetingOrder β N L R) (n : τ → ℕ)
    (x : τ → β → ℝ) (σ : ι → β) (r : κ → β) (A : τ → Finset κ)
    (hn : ∀ a, n a ≤ N)
    (hs : ∀ i, H.born (σ i) = 0 ∧ H.family (σ i) = 2 ∧ ∀ a, n a < H.died (σ i))
    (hr : ∀ a, ∀ j ∈ A a, H.born (r j) ≤ n a ∧ n a < H.died (r j) ∧ H.family (r j) = 2)
    (h0 : Monotone (fun i => H.pos 0 (σ i)))
    (hx : ∀ a i j, H.born i ≤ n a → n a < H.died i →
      H.born j ≤ n a → n a < H.died j → H.pos (n a) i ≤ H.pos (n a) j → x a i ≤ x a j) :
    Ordered (fun a i => x a (σ i)) (fun a j => x a (r j)) A := by
  have hb (i : ι) (a : τ) : H.born (σ i) ≤ n a := (hs i).1.le.trans (Nat.zero_le _)
  constructor
  · intro a i j hij
    refine hx a _ _ (hb i a) ((hs i).2.2 a) (hb j a) ((hs j).2.2 a) ?_
    exact same_family_order H (Nat.zero_le _) (hn a) (hs i).1.le (hs j).1.le
      ((hs i).2.2 a) ((hs j).2.2 a) ((hs i).2.1.trans (hs j).2.1.symm) (h0 hij)
  intro i j a b hja hjb hlt
  obtain ⟨ha,ha',hea⟩ := hr a j hja
  obtain ⟨hb',hdb,_⟩ := hr b j hjb
  have hd := (hs i).2.2
  have he := hea.trans (hs i).2.1.symm
  rcases le_total (n a) (n b) with hab|hab
  · have hp := lt_of_not_ge fun hp => hlt.not_ge (hx a _ _ (hb i a) (hd a) ha ha' hp)
    exact hx b _ _ hb' hdb (hb i b) (hd b)
      (same_family_order H hab (hn b) ha (hb i a) hdb (hd b) he hp.le)
  by_contra! hgt
  have hp := lt_of_not_ge fun hp => hgt.not_ge (hx b _ _ hb' hdb (hb i b) (hd b) hp)
  exact hlt.not_ge (hx a _ _ (hb i a) (hd a) ha ha'
    (same_family_order H hab (hn a) (hb i b) hb' (hd a) ha' he.symm hp.le))

end History
/-- Existence of absorption and localization in the middle-cell margin
(5.8). The discrepancy and the closing speed are required only before
the first contact, including its left limit. -/
theorem absorption_before_two {t₂ b D N : ℝ} {M X Y : ℝ → ℝ}
    (hb : 0 < b) (hN : 2 ≤ N) (hsmall : D/b < 1/(8*N))
    (hu : t₂ ∈ Icc (0:ℝ) (4/3))
    (hmain : ∀ s ∈ Icc (0:ℝ) 2, ∀ t ∈ Icc (0:ℝ) 2, |M s - M t| ≤ 2*|s-t|)
    (hc : ContinuousOn (fun t => M t - X t) (Icc 0 2))
    (hle : ∀ t ∈ Icc (0:ℝ) 2, X t ≤ M t)
    (hy : Y t₂ = M t₂)
    (hcloseX : ∀ t ∈ Icc (0:ℝ) 2, (∀ r ∈ Ico 0 t, X r < M r) →
      ∀ s ∈ Icc 0 t, b*(t-s) ≤ (M s-X s) - (M t-X t))
    (hcloseY : ∀ t ∈ Icc 0 t₂, b*(t₂-t) ≤ M t - Y t)
    (hd : ∀ t ∈ Icc 0 t₂, (∀ r ∈ Ico 0 t, X r < M r) → |Y t-X t| ≤ D) :
    ∃ t₁ ∈ Ico (0:ℝ) 2, X t₁ = M t₁ ∧ (∀ r ∈ Ico 0 t₁, X r < M r) ∧
      |t₁-t₂| ≤ D/b ∧ |X t₁ - Y t₂| < 1/(4*N) := by
  have hu' : t₂ ∈ Icc (0:ℝ) 2 := ⟨hu.1,by linarith only [hu.2]⟩
  have hN' : 0 < N := by linarith only [hN]
  have hs : D/b < 1/16 :=
    hsmall.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith only [hN]))
  let E := Icc (0:ℝ) 2 ∩ (fun t => M t-X t) ⁻¹' ({0} : Set ℝ)
  have hE : IsCompact E := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hne : E.Nonempty := by
    by_contra hn
    have hlt : ∀ t ∈ Icc (0:ℝ) 2, X t < M t := by
      intro t ht
      exact lt_of_le_of_ne (hle t ht) (fun he => hn ⟨t,ht,sub_eq_zero.mpr he.symm⟩)
    have h := hcloseX 2 ⟨by norm_num,le_rfl⟩
      (fun t ht => hlt t ⟨ht.1,ht.2.le⟩) t₂ hu'
    have h' := (abs_le.mp (hd t₂ (right_mem_Icc.mpr hu.1)
      (fun t ht => hlt t ⟨ht.1,ht.2.le.trans hu'.2⟩))).2
    rw [hy] at h'
    have hh : 2-t₂ ≤ D/b := (le_div_iff₀' hb).mpr (by
      linarith only [h,h',hle 2 ⟨by norm_num,le_rfl⟩])
    linarith only [hh,hs,hu.2]
  obtain ⟨t₁,h₁,hmin⟩ := hE.exists_isMinOn hne continuousOn_id
  have hx : X t₁ = M t₁ := (sub_eq_zero.mp (show M t₁-X t₁ = 0 from h₁.2)).symm
  have hpre : ∀ r ∈ Ico 0 t₁, X r < M r := by
    intro r hr
    have hmem : r ∈ Icc (0:ℝ) 2 := ⟨hr.1,hr.2.le.trans h₁.1.2⟩
    exact lt_of_le_of_ne (hle r hmem) (fun he => hr.2.not_ge
      (hmin (show r ∈ E from ⟨hmem,sub_eq_zero.mpr he.symm⟩)))
  obtain ⟨ht,hloc⟩ := absorption_location hb h₁.1 hu' hmain hx hy (fun s hs' => by
    simpa [hx] using hcloseX t₁ h₁.1 hpre s hs') hcloseY (fun t ht =>
      hd t ⟨ht.1,(le_min_iff.mp ht.2).2⟩
        (fun r hr => hpre r ⟨hr.1,hr.2.trans_le (le_min_iff.mp ht.2).1⟩))
  refine ⟨t₁,⟨h₁.1.1,by linarith only [(abs_le.mp ht).2,hs,hu.2]⟩,hx,hpre,ht,hloc.trans_lt ?_⟩
  rw [mul_div_assoc]
  refine (mul_lt_mul_of_pos_left hsmall zero_lt_two).trans_eq ?_
  field_simp
  ring

end Glass.Forward12

