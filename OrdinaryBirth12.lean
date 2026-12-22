import MeshRate12

/-! The sharper, intermediate inequality in (8.9), with the amount actually
distributed among ordinary labels retained under the integral. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {Q : ℝ × ℝ → JointBook (Fin L) κ ν}

def birthDensity (Q : ℝ × ℝ → JointBook (Fin L) κ ν) (z : ℝ × ℝ) : ℝ := issued (Q z)

def ordinaryBirths (Q : ℝ × ℝ → JointBook (Fin L) κ ν) (H : ℝ) : ℝ :=
  ∫ s in Icc 0 H, ∫ x, birthDensity Q (s,x)

structure BirthSheet (γ T : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (Q : ℝ × ℝ → JointBook (Fin L) κ ν) : Prop where
  integ : Integrable (birthDensity Q) (volume.prod volume)
  rows : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ Tad Tak Tkd, (F.P s x).rate = (Q (s,x)).jointRate ∧
      (Q (s,x)).JointRules (stateMatrix γ (reference γ) 0 0) T
        (F.a.labelDensity s x) (F.d.labelDensity s x) (F.k.labelDensity s x)
        (meshColumns γ F H₀ S s) Tad Tak Tkd ∧
      (issued (Q (s,x)) ≠ 0 → Candidates F H₀ S τ s x (Q (s,x)).w)

namespace BirthSheet
variable (d : BirthSheet γ T F H₀ S τ Q)
variable (f : FiniteRun γ V T F H₀ φ r S y) (b : LaunchRows γ T F H₀ S τ)
include d

theorem allocated :
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      0 ≤ birthDensity Q (s,x) ∧
        birthDensity Q (s,x) = ∑ i ∈ Sᶜ, (Q (s,x)).birth i := by
  filter_upwards [d.rows,ae_restrict_mem measurableSet_Icc] with s hr hs
  filter_upwards [hr] with x hx
  obtain ⟨_,_,_,_,hj,hcnd⟩ := hx
  have ha := F.a.density_pos hs x
  have hd := F.d.density_pos hs x
  have hk := F.k.density_pos hs x
  let P := Q (s,x)
  constructor
  · refine add_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => ?_)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun u _ => ?_)
    · refine mul_nonneg ?_ ?_
      · rcases hj.flag l i with h|h <;> simp [h]
      · simpa using (hj.ad l i).signed (Or.inl rfl) (ha l) (hd i)
    · simpa using (hj.ak l u).signed (Or.inl rfl) (ha l) (hk u)
  · change issued P = ∑ i ∈ Sᶜ, P.w i * issued P
    by_cases h : issued P = 0
    · simp [h]
    rw [← Finset.sum_mul]
    have hw : ∑ i ∈ Sᶜ, P.w i = 1 := by
      refine Eq.trans ?_ hj.weights.full.2.2
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      exact (hcnd h).no_principal i (by simpa using hi)
    rw [hw,one_mul]

include f b in
theorem group_rate (hc : IsCutProfile H₀) (A : Finset κ) (hinj : Set.InjOn τ A) :
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      (∑ i ∈ A, (F.P s x).rate (ld i)) ≤ 4*√(meshWidth 0 N) * birthDensity Q (s,x) := by
  filter_upwards [d.rows,d.allocated,ae_restrict_mem measurableSet_Icc] with s hr hn hs
  filter_upwards [hr,hn] with x hx hpos
  obtain ⟨_,_,_,he,hj,hcnd⟩ := hx
  have ha := F.a.density_pos hs x
  have hd := F.d.density_pos hs x
  have hk := F.k.density_pos hs x
  let P := Q (s,x)
  rw [he]
  calc
    _ ≤ ∑ i ∈ A, P.w i * issued P := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [JointBook.right]
      exact add_le_of_nonpos_left (pay_in_nonpos hj ha hd hk i)
    _ = (∑ i ∈ A, P.w i)*issued P := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      change _ ≤ _ * issued P
      by_cases hz : issued P = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_right _ hpos.1
      obtain ⟨u,_,hsite⟩ := (hcnd hz).cap hc f.plan.small.1 b.fine b.sites
      by_cases hp : ∃ i ∈ A, P.w i ≠ 0
      · obtain ⟨i,hi,hp⟩ := hp
        rw [Finset.sum_eq_single_of_mem i hi]
        · exact (hsite i hp).2.1
        intro j hj hne
        by_contra h
        exact hne (hinj hj hi ((hsite j h).1.trans (hsite i hp).1.symm))
      · push Not at hp
        rw [Finset.sum_eq_zero hp]
        positivity

include f b in
theorem group_mass (hc : IsCutProfile H₀) (hT : 0 < T)
    (ht : t ∈ Icc 0 H) (A : Finset κ) (hO : ∀ i ∈ A, i ∉ S) (hinj : Set.InjOn τ A)
    (hu : Spend F.a F.d F.k F.P (stateMatrix γ (reference γ) 0 0) T)
    :
    (∑ i ∈ A, F.d.m i t) ≤ 4 * √(meshWidth 0 N) * ordinaryBirths Q H := by
  let w := meshWidth 0 N
  have hH := ht.1.trans ht.2
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hi (i : κ) : IntegrableOn (spaceRate F.P (ld i)) (Icc 0 t) :=
    (f.rate_int hT _).mono_set hsub
  have eq (i : κ) (hi : i ∈ A) :
      F.d.m i t = ∫ s in Icc 0 t, spaceRate F.P (ld i) s := by
    rw [(f.balances hH hT t ht).2.1 i,TrialBand.signedMass,b.zero _ (hO _ hi),
      zero_add,intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]
    rfl
  rw [Finset.sum_congr rfl eq,← integral_finsetSum _ (fun i _ => hi i)]
  have hr := d.integ.integral_prod_left.const_mul (4*√w)
  have hineq : ∀ᵐ s ∂volume.restrict (Icc 0 t), (∑ i ∈ A, spaceRate F.P (ld i) s) ≤
      4*√w * ∫ x, birthDensity Q (s,x) := by
    apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [d.group_rate f b hc A hinj,hu.rate_slices,
      ae_restrict_of_ae d.integ.prod_right_ae] with s hs hj hd
    have hm := integral_mono_ae
      (integrable_finsetSum A (fun i _ => hj (ld i))) (hd.const_mul (4*√w)) hs
    rw [integral_finsetSum _ (fun i _ => hj (ld i)),integral_const_mul] at hm
    exact hm
  have hnn : ∀ᵐ s ∂volume.restrict (Icc 0 H), 0 ≤ 4*√w * ∫ x, birthDensity Q (s,x) := by
    filter_upwards [d.allocated] with s hs
    exact mul_nonneg (by positivity) (integral_nonneg_of_ae (hs.mono fun x hx => hx.1))
  refine (integral_mono_ae (integrable_finsetSum A fun i _ => hi i)
    hr.integrableOn hineq).trans ((setIntegral_mono_set hr.integrableOn hnn
      hsub.eventuallyLE).trans_eq ?_)
  exact integral_const_mul _ _

theorem total_bound (hT : 0 < T)
    (hb : TrialBand.BandBounds F.a F.d F.k V) :
    ordinaryBirths Q H ≤ 24 * (2*T/(stateMatrix γ (reference γ) 0 0)) * V^2 := by
  let h := stateMatrix γ (reference γ) 0 0
  have hh : 0 < h := exp_pos _
  have had := (F.a.overlap_integrable F.d).const_mul (2*(2*T/h))
  have hak := (F.a.overlap_integrable F.k).const_mul (2*T/h)
  refine (integral_mono_ae d.integ.integral_prod_left.integrableOn (had.add hak) ?_).trans ?_
  · filter_upwards [d.rows,ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae d.integ.prod_right_ae,
      (F.a.band_product_integrable F.d).prod_right_ae,
      (F.a.band_product_integrable F.k).prod_right_ae] with s hr hs hi hd hk
    have hm : (∫ x, birthDensity Q (s,x)) ≤ _ := integral_mono_ae hi
      ((hd.const_mul (2*(2*T/h))).add (hk.const_mul (2*T/h))) (by
        filter_upwards [hr] with x hx
        obtain ⟨_,_,_,_,hj,_⟩ := hx
        exact issued_bound hj hh hT.le (F.a.density_pos hs x) (F.d.density_pos hs x)
          (F.k.density_pos hs x))
    rw [integral_add' (hd.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul] at hm
    exact hm
  · rw [integral_add' had hak,integral_const_mul,integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hb.ad (by positivity : 0 ≤ 2*(2*T/h)))
      (mul_le_mul_of_nonneg_left hb.ak (by positivity : 0 ≤ 2*T/h))).trans_eq (by unfold h; ring)

include f b in
theorem window (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hH : 0 ≤ H) (hT : 0 < T) (hp : PrincipalMotion γ F S)
    (hv : V ∈ Ioc (0:ℝ) (1/24))
    (hsmall : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1) :
    ∀ t ∈ Icc 0 H, ∀ a : ℝ,
      (∫ z in Icc a (a+4*(meshWidth 0 N)^5), ∑ i ∈ Sᶜ, F.d.labelDensity t z i) ≤
      4 * √(meshWidth 0 N) * ordinaryBirths Q H := by
  obtain ⟨hu,hbands,_⟩ := f.bounds hH hv.1 hT hsmall
  obtain ⟨hl,hs⟩ := motion_and_starts b f.plan.small.1 f.bd hc
  obtain ⟨_,hsep⟩ := window_gaps hl hg f.motion f.plan hp f.centers hbands hv.2 hs
  intro t ht z
  let w := meshWidth 0 N
  let I := Icc z (z+4*w^5)
  let A := (Sᶜ).filter (fun i => 0 < F.d.m i t ∧ F.d.X i t ∈ Icc (z-w^5) (z+5*w^5))
  have hw : 0 < w := f.plan.small.1
  have hw' : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le f.plan.small.2 4) hw.le
  have hO (i : κ) (hi : i ∈ A) : i ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hi).1
  have hinj : Set.InjOn τ A := by
    intro i hi j hj hij
    obtain ⟨hmi,hxi₁,hxi₂⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hmj,hxj₁,hxj₂⟩ := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hh : w/2 ≤ |F.d.X i t - F.d.X j t| :=
      hsep t ht i (hO _ hi) j (hO _ hj) hij hmi hmj hne
    exact hh.not_gt (abs_lt.mpr ⟨by linarith only [hw,hw',hxi₁,hxj₂],
      by linarith only [hw,hw',hxi₂,hxj₁]⟩)
  have hbound := d.group_mass f b hc hT ht A hO hinj hu
  have hslice (x) (hx : x ∈ I) :
      (∑ i ∈ Sᶜ, F.d.labelDensity t x i) = ∑ i ∈ A, F.d.labelDensity t x i := by
    symm
    apply Finset.sum_filter_of_ne
    intro i _ hi
    have hp : 0 < F.d.m i t :=
      lt_of_le_of_ne (F.d.pos i _ ht) (Ne.symm (left_ne_zero_of_mul hi))
    refine ⟨hp,?_⟩
    have hdis : |x-F.d.X i t| < w^5 := by
      by_contra! h
      apply hi
      rw [TrialBand.labelDensity,(f.plan.right i).2,leafShape_zero f.plan.kernel
        (pow_pos hw 5) h,mul_zero]
    obtain ⟨hl,hu⟩ := abs_lt.mp hdis
    constructor <;> linarith only [hl,hu,hx.1,hx.2]
  change (∫ x in I, ∑ i ∈ Sᶜ, F.d.labelDensity t x i) ≤ _
  rw [setIntegral_congr_fun measurableSet_Icc hslice,
    integral_finsetSum _ (fun i _ => (F.d.label_spec ht i).2.2.integrableOn)]
  refine (Finset.sum_le_sum fun i _ => ?_).trans hbound
  exact (setIntegral_le_integral (F.d.label_spec ht i).2.2
    (ae_of_all _ (F.d.label_spec ht i).2.1)).trans_eq (F.d.label_mass i)

end BirthSheet
end Glass.Reverse12.Weighted

