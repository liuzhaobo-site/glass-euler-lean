import Paper.Sections.StationarySplit

/-! Ordinary stationary labels also propagate their births.
The source is the AD row. The other two rows give a multiplier. -/
noncomputable section
open MeasureTheory Filter Set
namespace Glass
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)


open Real
def stationaryBirth (r : ν) (t : ℝ) := ∫ x, (P t x).source r
def stationaryExponent (r : ν) :=
  leafCoefficient (k.signedMass (spaceRate P ∘ lk) r) (fun t => ∫ x, (P t x).driftK r)

def StationaryFactors (C V : ℝ) : Prop :=
  ∀ r s t, 0 ≤ s → s ≤ t → t ≤ H →
    let g := stationaryExponent k P r
    k.m r t = exp (∫ y in s..t, g y) * k.m r s +
      (∫ x in s..t, exp (∫ y in x..t, g y) * stationaryBirth P r x) ∧
    ∀ x ∈ Icc s t, exp (∫ y in x..t, g y) ∈ Icc (exp (-(C*V))) (exp (C*V))

def StationaryMeasurable (H : ℝ) : Prop :=
  ∀ r, AEStronglyMeasurable (fun z : ℝ × ℝ => (P z.1 z.2).driftK r)
    ((volume.restrict (Icc 0 H)).prod volume)

variable {a d k P}
theorem BookTrial.stationaryFactors (ht : BookTrial a d k P h B)
    (hw : StationaryMeasurable P H)
    (hs : TrialBand.BandBounds a d k V)
    (hH : 0 ≤ H) (hh : 0 < h) (hB : 0 ≤ B)
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l i, 0 ≤ (P t x).yad l i) :
    StationaryFactors k P (8*(36*B)) V := by
  intro r
  let M := k.signedMass (spaceRate P ∘ lk) r
  let u := fun t x => (P t x).driftK r
  let g := stationaryExponent k P r
  let b := stationaryBirth P r
  obtain ⟨hu,hb⟩ := ht.drift_split hh hB r (hw r)
  obtain ⟨hac,h₀,hm,hd⟩ := k.signed_balance ht.bk hH r
  have hc : ContinuousOn M (Icc 0 H) := by
    rw [← uIcc_of_le hH]
    exact hac.continuousOn
  have hd' : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      |u t x| ≤ 36*B*(max (M t) 0*k.φ r (x-k.X r t)) *
        (bandDensity a.X a.m a.φ t x + bandDensity d.X d.m d.φ t x) := by
    filter_upwards [ht.rows,ae_restrict_mem measurableSet_Icc] with t hr ht'
    filter_upwards [hr] with x hx
    obtain ⟨_,_,_,_,hrule⟩ := hx
    unfold M
    rw [← hm t ht']
    exact hrule.driftK_bound hh hB (a.density_pos ht' x) (d.density_pos ht' x)
      (k.density_pos ht' x) r
  obtain ⟨hr,he⟩ := leaf_time_rate a d (i := .k) (fun h => by cases h) (fun h => by cases h)
    hH (by positivity : 0 ≤ 36*B) (k.lip r) (k.speed r)
    (k.shape r) (k.compact r) (k.nonneg r) (k.prob r) hs.ta hs.td hc
    hu.integral_prod_left.aestronglyMeasurable hd'
  have hl : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      deriv M t = g t * max (M t) 0 + b t ∧ 0 ≤ b t := by
    filter_upwards [hd,he,hu.prod_right_ae,hb.prod_right_ae,hy] with t ht' he' hi hj hp
    constructor
    · rw [show deriv M t = spaceRate P (lk r) t from ht',
        show g t * max (M t) 0 = ∫ x, u t x from he'.symm]
      unfold b stationaryBirth u
      rw [← integral_add hi hj]
      exact integral_congr_ae (Eventually.of_forall fun x => (P t x).rate_stationary r)
    · exact integral_nonneg_of_ae (hp.mono fun x hx => (P t x).source_pos hx r)
  have sub (s t : ℝ) (hl : 0 ≤ s) (hlt : s ≤ t) (hu : t ≤ H) :
      AbsolutelyContinuousOnInterval M s t :=
    hac.mono (by rw [uIcc_of_le hH,uIcc_of_le hlt]; exact Icc_subset_Icc hl hu)
  have hn (x : ℝ) (hx : x ∈ Icc 0 H) : 0 ≤ M x := by
    apply balance_nonneg hx.1 (sub 0 x le_rfl hx.1 hx.2)
      (rate_on_subinterval le_rfl hx.1 hx.2 hr).1 h₀
    apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2)
    filter_upwards [hl] with y hy' using (le_add_of_nonneg_right hy'.2).trans_eq hy'.1.symm
  have mass (x : ℝ) (hx : x ∈ Icc 0 H) : k.m r x = M x :=
    (hm x hx).trans (max_eq_left (hn x hx))
  intro s t h₁ h₂ h₃
  rw [mass t ⟨h₁.trans h₂,h₃⟩,mass s ⟨h₁,h₂.trans h₃⟩]
  apply ordinary_mass_of_rate (b := b) h₁ h₂ h₃ hr (sub s t h₁ h₂ h₃)
  apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc h₁ h₃)
  filter_upwards [hl,ae_restrict_mem measurableSet_Icc] with x hx hy'
  exact hx.1.trans (by rw [max_eq_left (hn x hy')]; rfl)

end Glass
