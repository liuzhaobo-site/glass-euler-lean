import BirthPaper12

/-! In (9.5) retain only the contact mass actually born in the a,d rows.
No part of the allowance used for the lower comparison enters this definition. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T K b σ C t x w a δ η : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {H₀ φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}
    {S : Finset κ} {J : Finset (Fin L)} {M : Schedule H N S J}
    {r : Fin (10*N) ≃ ν} {D : Fin L → κ → ℝ} {y : ν → ℝ}
    {U : Fin L → ℝ} {bad : Fin L → Finset (Fin L)}



def rawBirth (Q : JointBook (Fin L) κ ν) (j : ν) : ℝ :=
  if Q.dest = j then ∑ l, ∑ i, Q.yad l i else 0

def rawSource (g : Fixed γ V F H₀ φ r S y J M D) (j : ν) (t : ℝ) :=
  ∫ x, rawBirth (meshData γ F H₀ r M g.mesh D (t,x)).book j

theorem rawSource_bound (hg : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) η a T)
    (hh : 0 ≤ H) (hv : V ∈ Ioc (0:ℝ) (1/4))
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (g : Fixed γ V F H₀ φ r S y J M D)
    (f : FiniteRun γ V T F H₀ φ r S y)
    (he : ∀ t ∈ Ico 0 H, Slice γ V (stateMatrix γ (reference γ) 0 0) η F t)
    (j : ν) :
    IntegrableOn (rawSource g j) (Icc 0 H) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 H), rawSource g j t ∈ Icc 0 (cellBirth F T j t) := by
  have hT := cal.2.2.2.1
  have hf := g.fine.trans (min_le_left _ _)
  obtain ⟨spend,_,_⟩ := f.bounds hh hv.1 hT hs
  obtain ⟨_,family⟩ := (single_data (H₀ := H₀) (S := S) f.obs he).family hg hc cal
    g.flag hf r M g.mesh
  let d := meshData γ F H₀ r M g.mesh D
  have hrow : Integrable (fun z => rawBirth (d z).book j) plane := by
    have hy := Kernel.sum (F:=fun l (_ : Unit) z => ∑ i, (d z).book.yad l i)
      (fun l => Kernel.sum (F:=fun i (_ : Unit) z => (d z).book.yad l i)
        (fun i => (family.ad_rates l i).2))
    obtain ⟨_,hp⟩ := (hy.weight (family.contact j) (B:=1)
      (by intro u z _; split <;> simp)).packet
    have hi := hp.dom.mono' (hp.meas ()).aestronglyMeasurable (by simpa using hp.bound ())
    change Integrable (fun z => (if (d z).dest = j then (1:ℝ) else 0) *
      (∑ l, ∑ i, (d z).book.yad l i)) plane at hi
    simpa only [rawBirth,Data.book,ite_mul,one_mul,zero_mul] using hi
  refine ⟨hrow.integral_prod_left.integrableOn,?_⟩
  have hmem : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ico 0 H := by
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [hmem,spend.rate_slices,(allowance_integrable F.k F.a F.d j (36*T)).prod_right_ae,
    ae_restrict_of_ae hrow.prod_right_ae] with t ht hrate hallow hi
  have hdom (x : ℝ) : rawBirth (d (t,x)).book j ∈ Icc 0 (receiving F T j t x) := by
    have ht' := Ico_subset_Icc_self ht
    have hr := calculated_rows (x := x) (r := r) (M := M) (hN := g.mesh)
      hg hc cal g.flag ht (he t ht) hf
    have hy (u i) : 0 ≤ (d (t,x)).book.yad u i :=
      (ad_contact hg hc hT ht' ⟨hv.1.le,hv.2⟩ (he t ht).mass f.motion (he t ht).control hr
        (fun _ v hv => routes_skip (x := x) M g.mesh H₀ F.d.X ht v hv)
        (by intro u i; simp only [meshData]; split <;> simp) u i).1
    refine ⟨?_,?_⟩
    · unfold rawBirth
      split
      · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun i _ => hy u i
      exact le_rfl
    rw [receiving,show (F.P t x).rate = _ from g.representative (t,x)]
    exact protected_contact hr (F.a.density_pos ht' x) (F.d.density_pos ht' x)
      (F.k.density_pos ht' x) cal.1 hT.le j
  have hiR : Integrable (receiving F T j t) := (hrate (lk j)).add hallow
  exact ⟨integral_nonneg (fun x => (hdom x).1),integral_mono hi hiR (fun x => (hdom x).2)⟩

theorem actual_weighted_birth (hg : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) η a T)
    (hh : 0 ≤ H) (hv : V ∈ Ioc (0:ℝ) (1/4))
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hclose : Closes γ T V)
    (hf : √(meshWidth 0 N) ≤ 1/(m:ℝ))
    (g : Fixed γ V F H₀ φ r S y J M D)
    (f : FiniteRun γ V T F H₀ φ r S y)
    (site : SiteRun γ V T F H₀ φ r S y J M.d.time)
    (slices : ∀ t ∈ Ico 0 H, Slice γ V (stateMatrix γ (reference γ) 0 0) η F t)
    (he : ∀ j, y (r j) = meshCenter N j) (hp : Listed F m P)
    (hM : 0 ≤ σ*b^3) (hd : 0 ≤ δ) (hδ : (m:ℝ)^8*m*δ ≤ σ*b^3)
    (target : TargetBounds F.a J D F.d.X H₀ (meshWidth 0 N) hm z P (σ*b^3) δ U bad) :
    let W := fun j => gridFactor hm z P (y j)
    let C := 2*(24*targetCoeff+8)*rowCoeff γ T
    (∀ j, IntegrableOn (fun t => W j t * rawSource g j t) (Icc 0 H)) ∧
    (∑ j, ∫ t in Icc 0 H, W j t * rawSource g j t) ≤ (1+8*(36*T)*V)*(C*V^3*(σ*b^3)) := by
  intro W C
  obtain ⟨_,hI,hcell⟩ := weighted_birth hg hc cal hh hv hs hclose hf g f site slices he hp
    hM hd hδ target
  have hW (j t) : 0 ≤ W j t := (theta_weight (Y := P t) hm z (y j)).1
  have ht (j) : ContinuousOn (W j) (Icc 0 H) ∧ AntitoneOn (W j) (Icc 0 H) := by
    refine factor_time hm z ?_ (y j)
    intro k hk hk'
    obtain ⟨i,hi⟩ := hp k hk hk'
    refine ⟨(F.d.lip i).continuousOn.congr hi,?_⟩
    intro s hs t ht hst
    change P t k ≤ P s k
    rw [hi s hs,hi t ht]
    linarith only [hst,(acoustic_secants (F.d.lip i) (f.plan.right i).1 hs ht hst).2]
  have htI (j) := rawSource_bound hg hc cal hh hv hs g f slices j
  have hi (j) := IntegrableOn.continuousOn_mul (ht j).1 (htI j).1 isCompact_Icc
  refine ⟨hi,le_trans (Finset.sum_le_sum fun j _ =>
    integral_mono_ae (hi j).integrable (hI j).integrable ?_) hcell⟩
  exact (htI j).2.mono fun t h => mul_le_mul_of_nonneg_left h.2 (hW j t)

end Glass.Reverse12.Weighted.RateMap

