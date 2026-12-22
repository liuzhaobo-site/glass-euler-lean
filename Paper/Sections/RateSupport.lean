import Paper.Sections.PaymentSite
import Paper.Sections.BookSlice

/-! §9.3. Locality of each signed allocation, including charges to
compensators and births on ordinary d labels with zero current mass. -/
noncomputable section
open MeasureTheory Set Real
open scoped Classical
namespace Glass

variable {ι κ ν : Type} {H h B w s x : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}
    {φ : ℝ → ℝ} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}

def bandsCenter (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (t : ℝ) (n : Labels ι κ ν) : ℝ :=
  Sum.elim (Sum.elim (fun l => a.X l t) (fun i => d.X i t)) (fun r => k.X r t) n

theorem MeshPlan.shape_support (hm : MeshPlan a d k P c J O φ w)
    (t : ℝ) (n : Labels ι κ ν) (y : ℝ) (hy : bandsShape a d k t n y ≠ 0) :
    |y - bandsCenter a d k t n| < 2*w := by
  have hw := hm.small.1
  have hw' : w^5 ≤ w := pow_le_of_le_one hw.le (by linarith [hm.small.2]) (by decide)
  apply lt_of_not_ge
  intro hfar
  apply hy
  rcases n with (l|i)|r <;> simp only [bandsCenter,bandsShape,Sum.elim_inl,Sum.elim_inr] at *
  · rw [(hm.left l).2]
    exact leafShape_zero hm.kernel (by positivity) (by linarith)
  · rw [(hm.right i).2]
    exact leafShape_zero hm.kernel (by positivity) (by linarith)
  · rw [(hm.stationary r).2.1]
    exact leafShape_zero hm.kernel (by positivity) hfar

private theorem small_width (hw : w ∈ Ioc (0:ℝ) (1/16)) : 4*w ≤ √w :=
  Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hw.2 hw.1.le])

variable [Fintype ι] [Fintype κ] [Fintype ν]

/-- A local gain, input or drift requires positive density at x. For the
other terms we use routing, without requiring positive receiving density. -/
theorem MeshPlan.rate_center (hm : MeshPlan a d k P c J O φ w)
    (hr : MeshPlan.RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (n : Labels ι κ ν) (hn : (P s x).rate n ≠ 0) :
    |x - bandsCenter a d k s n| ≤ 3*√w := by
  by_contra! hfar
  have hw := hm.small.1
  have hsmall := small_width hm.small
  have hsilent : ¬ Silent (P s x) := fun hz => hn (hz.rates.2.2.2 n)
  have hzero : bandsShape a d k s n x = 0 := by
    by_contra hz
    linarith only [hm.shape_support s n x hz,hsmall,hw,hfar]
  obtain ⟨hg,M,Tad,Tak,Tkd,he⟩ := hr
  have ha := a.density_pos hs x
  have hd := d.density_pos hs x
  have hk := k.density_pos hs x
  rcases n with (l|i)|r
  · change a.φ l (x-a.X l s) = 0 at hzero
    change 3*√w < |x-a.X l s| at hfar
    have hz : ¬ 0 < a.labelDensity s x l := by simp [TrialBand.labelDensity,hzero]
    have had (j : κ) : (P s x).ad l j = 0 := by
      by_contra h
      exact hz ((he.ad l j).inputs_pos (Or.inl rfl) (ha l) (hd j) (Or.inl h)).1
    have hak (j : ν) : (P s x).ak l j = 0 := by
      by_contra h
      exact hz ((he.ak l j).inputs_pos (Or.inl rfl) (ha l) (hk j) (Or.inl h)).1
    have hpay : (P s x).charge l = 0 := by
      by_contra h
      obtain ⟨_,_,r,_,_,hp,t,ht,hstep,hf⟩ := hm.charge ⟨hg,M,Tad,Tak,Tkd,he⟩ hs l h
      obtain ⟨_,hl,hu⟩ := charge_shift hw hm.kernel (a.lip l) (hm.left l).1
        hf ht hs hstep hp (show |c r - c r| ≤ w by simpa using hw.le)
      exact hfar.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    apply hn
    rw [show Sum.inl (Sum.inl l) = (la l : Labels ι κ ν) from rfl, CrossingBook.rate_a]
    simp [CrossingBook.gain,had,hak,hpay]
  · change d.φ i (x-d.X i s) = 0 at hzero
    change 3*√w < |x-d.X i s| at hfar
    have hz : ¬ 0 < d.labelDensity s x i := by simp [TrialBand.labelDensity,hzero]
    have had (l : ι) : (P s x).ad l i = 0 := by
      by_contra h
      exact hz ((he.ad l i).inputs_pos (Or.inl rfl) (ha l) (hd i) (Or.inl h)).2
    have hkd (r : ν) : (P s x).kd r i = 0 := by
      by_contra h
      exact hz ((he.kd r i).inputs_pos (Or.inr rfl) (hk r) (hd i) (Or.inl h)).2
    have hbirth : (P s x).birth i = 0 := by
      by_contra h
      have hi := (he.of_birth ha hd hk i h).1
      obtain ⟨t,ht,hstep,hl,hu⟩ := hg.launch hsilent i hi
      have hcell := abs_le.mp (hg.cell hsilent)
      have hv := acoustic_secants (d.lip i) (hm.right i).1 ht hs hstep.1
      exact hfar.not_ge (abs_le.mpr ⟨by linarith [hv.2,hstep.1,hcell.1],
        by linarith [hv.1,hstep.2,hcell.2]⟩)
    apply hn
    rw [show Sum.inl (Sum.inr i) = (ld i : Labels ι κ ν) from rfl, CrossingBook.rate_d]
    simp [CrossingBook.input,had,hkd,hbirth]
  · change k.φ r (x-k.X r s) = 0 at hzero
    change 3*√w < |x-k.X r s| at hfar
    have hz : ¬ 0 < k.labelDensity s x r := by simp [TrialBand.labelDensity,hzero]
    have hak (l : ι) : (P s x).yak l r = 0 := by
      by_contra h
      exact hz ((he.ak l r).inputs_pos (Or.inl rfl) (ha l) (hk r) (Or.inr h)).2
    have hkd (i : κ) : (P s x).ykd r i = 0 := by
      by_contra h
      exact hz ((he.kd r i).inputs_pos (Or.inr rfl) (hk r) (hd i) (Or.inr h)).1
    have hdest : (P s x).dest ≠ r := by
      intro heq
      rw [(hm.stationary r).2.2 s hs,← heq] at hfar
      linarith only [hfar,hg.cell hsilent,hw,hsmall]
    apply hn
    rw [show Sum.inr r = (lk r : Labels ι κ ν) from rfl, CrossingBook.rate_k]
    simp [hdest,hak,hkd]

theorem MeshPlan.rate_support (hm : MeshPlan a d k P c J O φ w)
    (hr : MeshPlan.RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (n : Labels ι κ ν) (hn : (P s x).rate n ≠ 0) :
    |x - bandsCenter a d k s n| ≤ 4*√w :=
  (hm.rate_center hr hs n hn).trans (by linarith [Real.sqrt_nonneg w])

theorem BookTrial.rate_support (ht : BookTrial a d k P h B)
    (hm : MeshPlan a d k P c J O φ w) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ n,
      (P t x).rate n ≠ 0 → |x - bandsCenter a d k t n| ≤ 4*√w := by
  filter_upwards [hm.good ht,ae_restrict_mem measurableSet_Icc] with t hr hs
  filter_upwards [hr] with x hx
  exact hm.rate_support hx hs

/-- The same budget also covers the distance to every point carrying
nonzero shape, so it does not require concentrating the receiving label. -/
theorem BookTrial.rate_shape_support (ht : BookTrial a d k P h B)
    (hm : MeshPlan a d k P c J O φ w) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ n,
      (P t x).rate n ≠ 0 → ∀ y, bandsShape a d k t n y ≠ 0 → |x - y| ≤ 4*√w := by
  filter_upwards [hm.good ht,ae_restrict_mem measurableSet_Icc] with t hr hs
  filter_upwards [hr] with x hx
  intro n hn y hy
  have hc := abs_le.mp (hm.rate_center hx hs n hn)
  have hf := abs_lt.mp (hm.shape_support t n y hy)
  have hw := small_width hm.small
  exact abs_le.mpr ⟨by linarith [hc.1,hf.2,hm.small.1],by linarith [hc.2,hf.1,hm.small.1]⟩

end Glass
