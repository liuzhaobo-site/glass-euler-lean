import Paper.Sections.InsideCompensator

/-! §9.1. Charge only a stationary label participating in an actual
KD row after the payer has entered. A constant upper mass on those rows
suffices for the transverse estimate, even if the bound fails elsewhere. -/
open MeasureTheory Set Filter
open scoped Classical
namespace Glass

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {h B H V : ℝ}

theorem CrossingBook.Rules.filtered_charge {P : CrossingBook ι κ ν}
    {a : ι → ℝ} {d : κ → ℝ} {k R : ν → ℝ}
    {M : Labels ι κ ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    (hr : P.Rules h B a d k M Tad Tak Tkd)
    (hh : 0 < h) (hB : 0 ≤ B) (hd : ∀ i, 0 ≤ d i) (hk : ∀ r, 0 ≤ k r)
    (J : Finset ι) (E : ι → Prop) (hR : ∀ r, 0 ≤ R r)
    (hpay : ∀ r i, P.kd r i ≠ 0 → E (P.payer r) → k r ≤ R r) :
    (∑ l ∈ J, if E l then P.charge l else 0) ≤ 2*B/h * ((∑ r, R r) * ∑ i, d i) := by
  rw [← Finset.sum_filter,Finset.sum_mul,Finset.mul_sum]
  unfold CrossingBook.charge
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.sum_comm,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_ite_eq _ _ (fun _ => -P.kd r i)]
  have hn : 0 ≤ 2*B/h := by positivity
  have hp := mul_nonneg (mul_nonneg hn (hR r)) (hd i)
  split
  · rename_i hon
    by_cases hz : P.kd r i = 0
    · rwa [hz,neg_zero]
    have hb := ((hr.kd r i).share (Or.inr rfl) (hk r) (hd i) rfl (Or.inl rfl)).bound
      hh hB (hk r) (hd i)
    rw [mul_assoc] at hb ⊢
    exact (neg_le_abs _).trans (hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hpay r i hz (Finset.mem_filter.mp hon).2) (hd i)) hn))
  exact hp

variable {L : ℕ} {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H}
    {k : TrialBand ν .k H} {P : ℝ → ℝ → CrossingBook (Fin L) κ ν}

theorem BookTrial.inside_charge (ht : BookTrial a d k P h B)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B) (hd : d.total H ≤ 2*V)
    (J : Finset (Fin L)) {p : ℝ → Fin L → Fin L → ℝ} {inside : Fin L → ℝ → Prop}
    {R : ν → ℝ} (hR : ∀ r, 0 ≤ R r)
    (hpay : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ r i, (P t x).kd r i ≠ 0 →
      Entered p inside ((P t x).payer r) t → k.m r t ≤ R r) :
    (∫ t in Icc 0 H, ∫ x, ∑ l ∈ J, if Entered p inside l t then (P t x).charge l else 0) ≤
      4*(2*B/h)*V*(∑ r, R r) := by
  let K : TrialBand ν .k H :=
    { k with m := fun r _ => R r
             cont := fun _ => continuousOn_const
             pos := fun r _ _ => hR r }
  have he : K.total H = ∑ r, R r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨s,_,he,_⟩ := runningMass_attains (K.cont r) (right_mem_Icc.mpr hH)
    exact he
  let f := fun t x => ∑ l ∈ J, if Entered p inside l t then (P t x).charge l else 0
  have hf : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      0 ≤ f t x ∧ f t x ≤ 2*B/h *
        (bandDensity K.X K.m K.φ t x * bandDensity d.X d.m d.φ t x) := by
    filter_upwards [ht.rows,hpay,ae_restrict_mem measurableSet_Icc] with t ha hp hm
    filter_upwards [ha,hp] with x hrow hcap
    obtain ⟨_,_,_,_,hr⟩ := hrow
    constructor
    · refine Finset.sum_nonneg fun l _ => ?_
      split
      · exact hr.charge_nonneg (d.density_pos hm x) (k.density_pos hm x) l
      exact le_rfl
    refine hr.filtered_charge hh hB (d.density_pos hm x) (k.density_pos hm x) J
      (fun l => Entered p inside l t) (K.density_pos hm x) ?_
    intro r i hn hin
    exact mul_le_mul_of_nonneg_right (hcap r i hn hin) (k.nonneg r _)
  calc
    _ ≤ ∫ t in Icc 0 H, 2*B/h * K.overlap d t := by
      refine integral_mono_of_nonneg ?_ ((K.overlap_integrable d).const_mul _) ?_
      · filter_upwards [hf] with t hu
        exact integral_nonneg_of_ae (hu.mono fun _ hx => hx.1)
      filter_upwards [hf,(K.band_product_integrable d).prod_right_ae] with t hu hi
      rw [TrialBand.overlap,← integral_const_mul]
      exact integral_mono_of_nonneg (hu.mono fun _ hx => hx.1)
        (hi.const_mul _) (hu.mono fun _ hx => hx.2)
    _ = 2*B/h * K.cross d H := integral_const_mul _ _
    _ ≤ 2*B/h * (4*V*K.total H) :=
      mul_le_mul_of_nonneg_left (K.cross_linear d (fun e => by cases e) hH hd) (by positivity)
    _ = _ := by rw [he]; ring

theorem BookTrial.entry_charge_total (ht : BookTrial a d k P h B)
    (hs : TrialBand.BandBounds a d k V) (hh : 0 < h) (hB : 0 ≤ B)
    {H₀ : ℝ → ℝ} {w : ℝ} {inside : Fin L → ℝ → Prop} {J : Finset (Fin L)}
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside)
    (hf : ∀ l ∈ J, a.m l 0 = compUpdate P H l)
    {R : ν → ℝ} (hR : ∀ r, 0 ≤ R r)
    (hpay : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ r i, (P t x).kd r i ≠ 0 →
      Entered (groupWeight H₀ w (fun i => a.X i 0)) inside ((P t x).payer r) t → k.m r t ≤ R r) :
    (∑ l ∈ J, entryLeaf a H₀ w inside l) ≤ 4*(2*B/h)*V*(∑ r, R r) :=
  (ht.entry_charge_sum hs hh hB he hf).trans (ht.inside_charge he.nonneg hh hB hs.td J hR hpay)

end Glass
