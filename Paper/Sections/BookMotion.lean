import Paper.Sections.BookFields

/-! The spatial and mean equations before the total estimate. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V h B : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν)


variable {γ : ℝ} {p : State} {U : Path} {A : ℝ → GasMatrix}
    {v m : ℝ → Labels ι κ ν → ℝ} {R : ℝ → Labels ι κ ν → GasMatrix}

structure BookMotion (γ : ℝ) (p : State) (U : Path) (A : ℝ → GasMatrix)
    (v m : ℝ → Labels ι κ ν → ℝ) (R : ℝ → Labels ι κ ν → GasMatrix) : Prop where
  physical : ∀ t ∈ Icc 0 H, ∀ x, Physical γ (U t x)
  speed : ∀ t ∈ Icc 0 H, ∀ n, |v t n| ≤ 2
  left : ∀ t ∈ Icc 0 H, ∀ l, m t (la l) ∈ Icc 0 (a.total t) ∧
    R t (la l) = shockField γ (-1) (m t (la l))
  right : ∀ t ∈ Icc 0 H, ∀ i, m t (ld i) ∈ Icc 0 (d.total t) ∧
    R t (ld i) = shockField γ 1 (m t (ld i))
  fixed : ∀ t ∈ Icc 0 H, ∀ r, R t (lk r) = gasGenerator γ 0 (-1) 0 ∧ v t (lk r) = 0
  mean : ∀ t ∈ Icc 0 H, (∫ x in Ioo (0:ℝ) 1, stateMatrix γ (U t x)) = A t
  start : A 0 = stateMatrix γ p
  ac : AbsolutelyContinuousOnInterval A 0 H
  evolution : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t =
    -(∫ x in (0:ℝ)..1, stateMatrix γ (U t x) * mixPhi (fun i => bandsQ a d k t i x) (v t) (R t))
  spatial : ∀ t ∈ Icc 0 H, ∀ x, HasDerivAt (fun y => stateMatrix γ (U t y))
    (stateMatrix γ (U t x) * mixR (fun i => bandsQ a d k t i x) (R t)) x

variable {a d k}
theorem BookMotion.fields (hm : BookMotion a d k γ p U A v m R)
    {t : ℝ} (ht : t ∈ Icc 0 H) (hb : bandsMass a d k t ≤ 2*V) :
    (∀ l, m t (la l) ∈ Icc 0 (2*V)) ∧ ∀ i, m t (ld i) ∈ Icc 0 (2*V) := by
  unfold bandsMass at hb
  have ha := a.nonneg_total ht
  have hd := d.nonneg_total ht
  have hk := k.nonneg_total ht
  exact ⟨fun l => Icc_subset_Icc_right (by linarith : a.total t ≤ 2*V) (hm.left t ht l).1,
    fun i => Icc_subset_Icc_right (by linarith : d.total t ≤ 2*V) (hm.right t ht i).1⟩

theorem BookMotion.system (hm : BookMotion a d k γ p U A v m R)
    {T J : ℝ} (hT : T ∈ Icc 0 H) (hb : bandsMass a d k T ≤ 2*V)
    (hj : ∀ t ∈ Icc 0 T, (∑ i, if R t i = gasGenerator γ 0 (-1) 0 then
      ∫ x, bandsQ a d k t i x else 0) ≤ J*V^3) :
    TrialSystem γ T V J p U A (bandsQ a d k) v R := by
  have hsub : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right hT.2
  have h (s : ℝ) (hs : s ∈ Icc 0 T) :=
    (bandsMass_mono a d k (hsub hs) hT hs.2).trans hb
  refine ⟨fun t ht => hm.physical t (hsub ht),fun t ht => bandsQ_spec a d k (hsub ht),
    fun t ht => hm.speed t (hsub ht),?_,
    fun t ht => (bandsQ_mass a d k (hsub ht)).trans (h t ht), hj,
    fun t ht => hm.mean t (hsub ht),hm.start,hm.ac.mono ?_,
    ae_restrict_of_ae_restrict_of_subset hsub hm.evolution,fun t ht => hm.spatial t (hsub ht)⟩
  · intro t ht n
    have hf := hm.fields (hsub ht) (h t ht)
    rcases n with (l|i)|r
    · exact Or.inr ⟨-1,Or.inl rfl,_,hf.1 l,(hm.left t (hsub ht) l).2⟩
    · exact Or.inr ⟨1,Or.inr rfl,_,hf.2 i,(hm.right t (hsub ht) i).2⟩
    exact Or.inl (hm.fixed t (hsub ht) r)
  · rw [uIcc_of_le hT.1,uIcc_of_le (hT.1.trans hT.2)]
    exact hsub

/-- On a prefix the coefficient J is allowed to depend on V. Only the
crude bound by the total mass enters the column argument. -/
theorem BookMotion.preliminary (hm : BookMotion a d k γ p U A v m R)
    {T : ℝ} (hT : T ∈ Icc 0 H) (hV : 0 < V) (hb : bandsMass a d k T ≤ 2*V) :
    TrialSystem γ T V (2*V/V^3) p U A (bandsQ a d k) v R := by
  apply hm.system hT hb
  intro t ht
  have h : t ∈ Icc 0 H := Icc_subset_Icc_right hT.2 ht
  rw [div_mul_cancel₀ _ (by positivity)]
  refine le_trans (Finset.sum_le_sum ?_)
    ((bandsQ_mass a d k h).trans ((bandsMass_mono a d k h hT ht.2).trans hb))
  intro n _
  split
  · exact le_rfl
  exact integral_nonneg (bandsQ_spec a d k h n).2.1

end Glass
