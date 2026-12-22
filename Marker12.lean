import Paper.Sections.MarkerExist

/-! §5.5–5.6. The main shock X is given. The lower and upper marker
speeds apply only in the quarter-width strip to the left of X.
No modification of the field occurs in the resulting flow equation. -/
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace Glass.Marker12

variable {T l p q U : ℝ} {K : ℝ≥0}

/-- Two-sided secant bounds on the actual main shock. -/
def Speed (T l p : ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
    l*(t-s) ≤ X t - X s ∧ X t - X s ≤ p*(t-s)

theorem local_gap {X Y : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {s : ℝ}
    (hl : 0 < l) (hlp : l ≤ p) (hpq : p < q) (hqu : q ≤ U)
    (hs : s ∈ Icc 0 T) (hsmall : (U-l)*T < 1/4)
    (hX : Speed T l p X) (hY : MarkerFlow T V Y) (hanchor : Y s = X s)
    (hm : ∀ x, Measurable fun t => V t x)
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith K (V t))
    (hstrip : ∀ t ∈ Icc 0 T, ∀ y, X t - y ∈ Icc 0 (1/4) → V t y ∈ Icc q U) :
    ∀ t ∈ Icc 0 s, (q-p)*(s-t) ≤ X t - Y t ∧ X t - Y t ≤ (U-l)*(s-t) ∧
      X t - Y t < 1/4 := by
  let W := fun t y => min U (max q (V t y))
  have hW (t y : ℝ) : W t y ∈ Icc q U :=
    ⟨le_min hqu (le_max_left _ _),min_le_left _ _⟩
  have hi : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have hs' := right_mem_Icc.mpr hs.1
  have hq := (hl.trans_le hlp).trans hpq
  obtain ⟨Z,hZ,hz⟩ := marker_exists (F := W) (K := K) (B := U)
    (fun x => measurable_const.min (measurable_const.max (hm x)))
    (fun t ht => ((hL t (hi ht)).const_max q).const_min U)
    (fun t _ x => by rw [abs_of_pos (hq.trans_le (hW t x).1)]; exact (hW t x).2) hs' (X s)
  have hgap (t) (ht : t ∈ Icc 0 s) :
      (q-p)*(s-t) ≤ X t - Z t ∧ X t - Z t ≤ (U-l)*(s-t) ∧ X t - Z t < 1/4 := by
    have hlo := hZ.lower (m := q) (fun r _ y => (hW r y).1) ht hs' ht.2
    obtain ⟨hint,he⟩ := hZ t ht s hs' ht.2
    have hup := intervalIntegral.integral_mono_on ht.2 hint
      (intervalIntegrable_const (c := U)) (fun r _ => (hW r (Z r)).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,← he,hz] at hup
    rw [hz] at hlo
    obtain ⟨h₁,h₂⟩ := hX t (hi ht) s hs ht.2
    have h₃ : X t - Z t ≤ (U-l)*(s-t) := by linarith only [hup,h₁]
    have h₄ := mul_le_mul_of_nonneg_left (show s-t ≤ T by linarith only [ht.1,hs.2])
      (sub_nonneg.mpr (hlp.trans (hpq.le.trans hqu)))
    exact ⟨by linarith only [hlo,h₂],h₃,h₃.trans_lt (h₄.trans_lt hsmall)⟩
  have horig : MarkerFlow s V Z := by
    intro t ht u hu htu
    obtain ⟨hint,he⟩ := hZ t ht u hu htu
    have heq : EqOn (fun r => V r (Z r)) (fun r => W r (Z r)) (uIcc t u) := by
      intro r hr
      have hr' := uIcc_subset_Icc ht hu hr
      have h := hgap r hr'
      obtain ⟨ha,hb⟩ := hstrip r (hi hr') (Z r)
        ⟨(mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr hr'.2)).trans h.1,h.2.2.le⟩
      exact (show V r (Z r) = min U (max q (V r (Z r))) by rw [max_eq_right ha,min_eq_right hb])
    refine ⟨(intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).mpr hint,?_⟩
    rwa [intervalIntegral.integral_congr heq]
  have hy : MarkerFlow s V Y := fun t ht u hu htu => hY t (hi ht) u (hi hu) htu
  have heq := marker_eq (hx := hy) (hy := horig) (K := K)
    (fun t ht => hL t (hi ht)) hs' (hanchor.trans hz.symm)
  intro t ht
  rw [heq ht]
  exact hgap t ht

variable {A : Type*} [TopologicalSpace A] {n : ℕ} {X : A → ℝ → ℝ} {x : Fin n → ℝ}

/-- Time-of-arrival continuity from a uniform lower secant bound.
The main path need not itself be a flow of the averaged field. -/
theorem main_hits (hT : 0 ≤ T) (hl : 0 < l)
    (hX : ∀ a, Speed T l p (X a)) (h0 : ∀ a, X a 0 = 0)
    (hc : Continuous X) (hx : ∀ i, x i ∈ Ioc 0 (l*T)) (hxi : StrictMono x) :
    ∃ s : A → Fin n → ℝ, Continuous s ∧ ∀ a, StrictMono (s a) ∧
      ∀ i, s a i ∈ Ioc 0 T ∧ X a (s a i) = x i := by
  have hlo := left_mem_Icc.mpr hT
  have hhi := right_mem_Icc.mpr hT
  have hmono (a) : StrictMonoOn (X a) (Icc 0 T) := by
    intro r hr t ht hrt
    exact sub_pos.mp ((mul_pos hl (sub_pos.mpr hrt)).trans_le ((hX a r hr t ht hrt.le).1))
  have hcont (a) : ContinuousOn (X a) (Icc 0 T) := by
    suffices LipschitzOnWith (Real.toNNReal p) (X a) (Icc 0 T) from this.continuousOn
    have hh (r) (hr : r ∈ Icc 0 T) (t) (ht : t ∈ Icc 0 T) (hrt : r ≤ t) :
        dist (X a t) (X a r) ≤ (Real.toNNReal p : ℝ) * dist t r := by
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hrt),
        abs_of_nonneg (sub_nonneg.mpr ((hmono a).monotoneOn hr ht hrt))]
      exact (hX a r hr t ht hrt).2.trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (sub_nonneg.mpr hrt))
    refine LipschitzOnWith.of_dist_le_mul fun t ht r hr => ?_
    rcases le_total r t with h|h
    · exact hh r hr t ht h
    rw [dist_comm,dist_comm t r]
    exact hh t ht r hr h
  have hit (a) (i) : ∃ t ∈ Ioc 0 T, X a t = x i := by
    have h := (hX a 0 hlo T hhi hT).1
    rw [h0 a,sub_zero,sub_zero] at h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT (hcont a)
      (show x i ∈ Icc (X a 0) (X a T) from
        ⟨by rw [h0 a]; exact (hx i).1.le,(hx i).2.trans h⟩)
    have ht' := ((hmono a).lt_iff_lt hlo ht).mp (by rw [h0 a,he]; exact (hx i).1)
    exact ⟨t,⟨ht',ht.2⟩,he⟩
  choose s hs he using hit
  have hi a i := Ioc_subset_Icc_self (hs a i)
  refine ⟨s,?_,fun a => ⟨?_,fun i => ⟨hs a i,he a i⟩⟩⟩
  · apply continuous_pi
    intro i
    rw [continuous_iff_continuousAt]
    intro a
    change Tendsto (fun z => s z i) (𝓝 a) (𝓝 (s a i))
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun z => |X z (s a i) - x i| / l) (𝓝 a) (𝓝 0) := by
      have h := (((continuous_apply (s a i)).comp hc).tendsto a).sub_const (x i)
      simpa [Function.comp_def,he] using h.abs.div_const l
    apply squeeze_zero (fun _ => dist_nonneg) _ hlim
    intro z
    rw [Real.dist_eq,le_div_iff₀ hl,mul_comm]
    rcases le_total (s a i) (s z i) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
      have h' := (hX z _ (hi a i) _ (hi z i) h).1
      rw [he z i] at h'
      exact h'.trans (le_abs_self _)
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      have h' := (hX z _ (hi z i) _ (hi a i) h).1
      rw [he z i] at h'
      exact h'.trans (le_abs_self _)
  · intro i j hij
    apply ((hmono a).lt_iff_lt (hi a i) (hi a j)).mp
    rw [he,he]
    exact hxi hij

variable {V : A → ℝ → ℝ → ℝ} {e : A → A → ℝ → ℝ} {B : ℝ}

/-- Equations (5.5)–(5.6). The global absolute bound B is used for
existence and stability of the original flow up to T. The sharper velocity
bounds q,U are required only in the moving strip, even at the endpoints. -/
theorem marker_launch_local (hT : 0 ≤ T) (hl : 0 < l) (hlp : l ≤ p)
    (hpq : p < q) (hqu : q ≤ U) (hsmall : (U-l)*T < 1/4)
    (hX : ∀ a, Speed T l p (X a)) (h0 : ∀ a, X a 0 = 0)
    (hc : Continuous X) (hx : ∀ i, x i ∈ Ioc 0 (l*T)) (hxi : StrictMono x)
    (hM : ∀ a y, Measurable fun t => V a t y)
    (hL : ∀ a t, t ∈ Icc 0 T → LipschitzWith K (V a t))
    (hB : ∀ a t, t ∈ Icc 0 T → ∀ y, |V a t y| ≤ B)
    (he : ∀ a z, IntegrableOn (e a z) (Icc 0 T))
    (hd : ∀ a z, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ y, |V a t y - V z t y| ≤ |e a z t|)
    (hm : ∀ a, Tendsto (fun z => ∫ t in Icc 0 T, |e a z t|) (𝓝 a) (𝓝 0))
    (hstrip : ∀ a t, t ∈ Icc 0 T → ∀ y, X a t - y ∈ Icc 0 (1/4) → V a t y ∈ Icc q U) :
    ∃ (s : A → Fin n → ℝ) (Y : A → Fin n → ℝ → ℝ),
      Continuous s ∧ Continuous Y ∧ Continuous (fun a i => -Y a i 0) ∧
      ∀ a, StrictMono (s a) ∧ StrictMono (fun i => -Y a i 0) ∧
        (∀ i j, i < j → ∀ t ∈ Icc 0 (s a i), Y a j t < Y a i t) ∧
        ∀ i, s a i ∈ Ioc 0 T ∧ X a (s a i) = x i ∧
          MarkerFlow T (V a) (Y a i) ∧ Y a i (s a i) = x i ∧
          -Y a i 0 ∈ Ioo (0:ℝ) (1/4) ∧
          ∀ t ∈ Icc 0 (s a i), (q-p)*(s a i-t) ≤ X a t-Y a i t ∧
            X a t-Y a i t ≤ (U-l)*(s a i-t) ∧ X a t-Y a i t < 1/4 := by
  obtain ⟨s,hs,hss⟩ := main_hits hT hl hX h0 hc hx hxi
  have htr (i : Fin n) := marker_family (u := fun a => s a i) (b := fun _ => x i)
    hT hM hL hB he hd hm ((continuous_apply i).comp hs)
    (fun a => Ioc_subset_Icc_self ((hss a).2 i).1) continuous_const
  choose W hw hw' using htr
  let Y := fun a i => W i a
  have hY : Continuous Y := continuous_pi hw
  refine ⟨s,Y,hs,hY,continuous_pi (fun i =>
    ((continuous_apply 0).comp ((continuous_apply i).comp hY)).neg),?_⟩
  intro a
  have ht (i) := Ioc_subset_Icc_self ((hss a).2 i).1
  have gap (i) := local_gap hl hlp hpq hqu (ht i) hsmall (hX a) (hw' i a).1
    ((hw' i a).2.trans ((hss a).2 i).2.symm) (hM a) (hL a) (hstrip a)
  have order (i j : Fin n) (hij : i < j) (t : ℝ) (h : t ∈ Icc 0 (s a i)) :
      Y a j t < Y a i t := by
    have hlt := (hss a).1 hij
    have hgap := (gap j _ ⟨(ht i).1,hlt.le⟩).1
    have hfinal : Y a j (s a i) < Y a i (s a i) := by
      change W j a (s a i) < W i a (s a i)
      rw [(hw' i a).2,← ((hss a).2 i).2]
      exact sub_pos.mp ((mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hlt)).trans_le hgap)
    by_contra! hrev
    have ht' : t ∈ Icc 0 T := ⟨h.1,h.2.trans (ht i).2⟩
    have hcont := (((hw' j a).1.continuous hT).sub
      ((hw' i a).1.continuous hT)).mono (Icc_subset_Icc h.1 (ht i).2)
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' h.2 hcont
      (show (0:ℝ) ∈ Icc (W j a (s a i)-W i a (s a i)) (W j a t-W i a t) from
        ⟨sub_nonpos.mpr hfinal.le,sub_nonneg.mpr hrev⟩)
    exact hfinal.ne (marker_unique (hL a) (hw' j a).1 (hw' i a).1
      (Icc_subset_Icc ht'.1 (ht i).2 hu) (ht i) hu.2 (sub_eq_zero.mp hu'))
  refine ⟨(hss a).1,fun i j hij => neg_lt_neg
    (order i j hij 0 (left_mem_Icc.mpr (ht i).1)),order,?_⟩
  intro i
  refine ⟨((hss a).2 i).1,((hss a).2 i).2,(hw' i a).1,(hw' i a).2,?_,gap i⟩
  have h := gap i 0 (left_mem_Icc.mpr (ht i).1)
  rw [h0 a,zero_sub,sub_zero] at h
  exact ⟨(mul_pos (sub_pos.mpr hpq) ((hss a).2 i).1.1).trans_le h.1,h.2.2⟩

end Glass.Marker12
