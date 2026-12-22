import TraceFive12
import Average12
import Paper.Sections.CoordSize
import Paper.Sections.Moment
open Real Set MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Glass.TrainMesh12
open New12 Walk12 Walk12.Chain Initial12 Interaction12

def speedAt (γ : ℝ) (u : State) := acousticC γ (log (pressure γ u)) (entropy γ u)

variable {γ δ ε C L V η r c b T ν : ℝ} {K : Set Point} {n m : ℕ}
  {d : TrainData n c b} {F W : Path} {Y : ℝ → ℝ}

theorem speed_measurable (γ : ℝ) : Measurable (speedAt γ) := by
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hp : Measurable (pressure γ) :=
    (measurable_const.div (hc 0)).mul ((hc 2).sub (((hc 1).pow_const 2).div_const 2))
  unfold speedAt acousticC cOut
  exact measurable_const.mul ((measurable_const.mul (measurable_const.add hp.log)).sub
    ((entropy_measurable γ).div_const _)).exp

theorem speed_lip (hg : 1 < γ) {R : Set State} (hR : IsCompact R)
    (hr : R ⊆ {u | Physical γ u}) : ∃ A : ℝ≥0, LipschitzOnWith A (speedAt γ) R := by
  have hq : ContDiffOn ℝ 1 (fun u => log (pressure γ u)) {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  have hs : ContDiffOn ℝ 1 (entropy γ) {u | Physical γ u} :=
    (entropy_smooth hg).of_le (by decide)
  have hd : ContDiffOn ℝ 1 (speedAt γ) {u | Physical γ u} := by
    unfold speedAt acousticC cOut
    exact contDiffOn_const.mul ((contDiffOn_const.mul (contDiffOn_const.add hq)).sub
      (hs.div_const _)).exp
  exact ((hd.locallyLipschitzOn (physical_convex hg)).mono hr).exists_lipschitzOnWith_of_compact hR

theorem speed_average {A : ℝ≥0} {R : Set State} (hR : IsCompact R)
    (ha : LipschitzOnWith A (speedAt γ) R)
    {f g : Profile} (hf : Integrable f (dx 6)) (hg : Integrable g (dx 6))
    (hf' : ∀ᵐ x ∂dx 6, f x ∈ R) (hg' : ∀ᵐ x ∂dx 6, g x ∈ R)
    {y : ℝ} (hν : 0 < ν) (hl : 0 ≤ y-ν) (hu : y < 6) :
    |(∫ x in (y-ν)..y, speedAt γ (f x))/ν -
      (∫ x in (y-ν)..y, speedAt γ (g x))/ν| ≤ A*l1 6 f g/ν := by
  have : IsFiniteMeasure (dx 6) := by unfold dx; infer_instance
  have sub : Ioc (y-ν) y ⊆ Ioo 0 6 :=
    fun _ hx => ⟨hl.trans_lt hx.1,hx.2.trans_lt hu⟩
  obtain ⟨B,hB⟩ := hR.exists_bound_of_continuousOn ha.continuousOn
  have hi (u : Profile) (h : Integrable u (dx 6)) (hu : ∀ᵐ x ∂dx 6, u x ∈ R) :
      Integrable (fun x => speedAt γ (u x)) (dx 6) :=
    (integrable_const B).mono'
      ((speed_measurable γ).comp_aemeasurable h.aemeasurable).aestronglyMeasurable
      (hu.mono fun _ hx => hB _ hx)
  have hle := sub_le_self y hν.le
  rw [← sub_div,abs_div,abs_of_pos hν,intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle,← integral_sub
      ((hi f hf hf').mono_measure (Measure.restrict_mono sub le_rfl))
      ((hi g hg hg').mono_measure (Measure.restrict_mono sub le_rfl)),← Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ hν.le
  refine (norm_integral_le_integral_norm _).trans ?_
  have hfg := ((hi f hf hf').sub (hi g hg hg')).norm
  refine (setIntegral_mono_set hfg (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall sub)).trans ?_
  unfold l1
  rw [← integral_const_mul]
  apply integral_mono_ae hfg ((hf.sub hg).norm.const_mul _)
  filter_upwards [hf',hg'] with x hx hy
  exact ha.norm_sub_le hx hy


theorem Passage.range (a : Passage d K γ δ ε C L V η r m F Y)
    {k : ℕ} (hk : k ≤ a.x.n) {t : ℝ} (ht : t ∈ Icc (a.x.t k) (a.x.t (k+1))) :
    F t = slabProfile γ (a.x.b k) t ∧
    ∀ y, F t y ∈ insert (reference γ) (rowGas γ '' K) := by
  obtain ⟨M,B,hE⟩ := a.evolves
  obtain ⟨hs,hf,_,_,hp,he,_⟩ := hE.2.2.2.2 k hk
  have eq : F t = slabProfile γ (a.x.b k) t := (hs t ht).2
  refine ⟨eq,?_⟩
  intro y
  rw [eq]
  let u := a.x.b k
  let j := index u t y
  change slabState γ u j ∈ _
  have hj : j ≤ u.m := (Finset.card_filter_le _ _).trans_eq (by simp)
  rcases hj.eq_or_lt with h|h
  · rw [h]
    have ee : u.p u.m = u.p 0 := he
    exact Or.inl (by unfold slabState; rw [ee]; exact hp)
  let i : Fin u.m := ⟨j,h⟩
  have hi : (u.f i).OnRow γ δ 2 K (u.p j) (u.p (j+1)) (u.s i) := hf i
  refine Or.inr ⟨u.p j,?_,rfl⟩
  cases e : u.f i with
  | wave p l σ => rw [e] at hi; exact hi.2.2.1
  | auxiliary v => rw [e] at hi; exact hi.1


theorem uniform_average (hg : 1 < γ) (hk : IsCompact K)
    (hw : Admissible γ 6 8 W) (hi : ∀ t ∈ Icc (0:ℝ) 2, Integrable (W t) (dx 6)) :
    ∃ A : ℝ≥0, ∀ {δ η : ℝ} {m : ℕ} {F : Path} {M : ℝ → ℝ}
      (a : Passage d K γ δ ε C L V η r m F M)
      {k : ℕ} (_ : k ≤ a.x.n) {t : ℝ} (_ : t ∈ Icc (0:ℝ) 2)
      (_ : t ∈ Icc (a.x.t k) (a.x.t (k+1))) {ν y : ℝ},
      0 < ν → 0 ≤ y-ν → y < 6 →
      |(∫ z in (y-ν)..y, speedAt γ (W t z))/ν -
       (∫ z in (y-ν)..y, Refine12.sound γ ((a.x.b k).p (index (a.x.b k) t z)))/ν| ≤
        A*l1 6 (F t) (W t)/ν := by
  obtain ⟨R,hR,hr,hw'⟩ := hw.2.1
  let S := insert (reference γ) (rowGas γ '' K) ∪ R
  have hs : IsCompact S := ((hk.image (rowGas_smooth γ).continuous).insert _).union hR
  have hp : S ⊆ {u | Physical γ u} := by
    rintro u ((rfl|⟨p,_,rfl⟩)|h)
    · exact physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
    · exact gasState_physical hg _ _ _
    exact hr h
  obtain ⟨A,ha⟩ := speed_lip hg hs hp
  refine ⟨A,?_⟩
  intro δ η m F M a k hk' t ht hu ν y hν hl hy
  obtain ⟨D,B,hE⟩ := a.evolves
  obtain ⟨_,_,est⟩ := anchored_estimates hg hk
  have ht' : t ∈ Icc (0:ℝ) 8 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  have hf := ((est (by norm_num) (by norm_num) le_rfl (hE.trial 6)).1.2 t ht').1
  obtain ⟨eq,hmem⟩ := a.range hk' hu
  have he (z : ℝ) : speedAt γ (F t z) =
      Refine12.sound γ ((a.x.b k).p (index (a.x.b k) t z)) := by
    rw [eq,speedAt,slabProfile,slabState,rowGas,gasState_pressure hg,
      gasState_entropy hg,log_exp]
    rfl
  rw [abs_sub_comm]
  simp_rw [← he]
  exact speed_average hs ha hf (hi t ht) (ae_of_all _ fun z => Or.inl (hmem z))
    ((hw' t ht').mono fun _ h => Or.inr h) hν hl hy


theorem average_eventually (hg : 1 < γ) (hk : IsCompact K)
    (hw : Admissible γ 6 8 W) (hi : ∀ t ∈ Icc (0:ℝ) 2, Integrable (W t) (dx 6))
    {F : ℕ → Path} {X : ℕ → ℝ → ℝ} {k : ℕ → ℕ}
    (lim : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 8, l1 6 (F (k n) t) (W t) < ζ)
    {e : ℝ} (he : 0 < e) (hν : 0 < ν) :
    ∀ᶠ j in atTop, ∀ (a : Passage d K γ (r*mesh (k j)) ε C L V (mesh (k j)/2) r
        (k j) (F (k j)) (X (k j))) (Y : ℝ → ℝ) (T : ℝ), T ≤ 2 →
      (∀ t ∈ Icc 0 T, 0 ≤ Y t-ν ∧ Y t < 6) →
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        deriv Y t = (∫ z in (Y t-ν)..Y t, speedAt γ (W t z))/ν) →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ l ≤ a.x.n, t ∈ Ioo (a.x.t l) (a.x.t (l+1)) →
        |deriv Y t - (∫ z in (Y t-ν)..Y t,
          Refine12.sound γ ((a.x.b l).p (index (a.x.b l) t z)))/ν| ≤ e := by
  obtain ⟨A,hA⟩ := uniform_average (d := d) (ε := ε) (C := C) (L := L) (V := V)
    (r := r) hg hk hw hi
  filter_upwards [lim (e*ν/(A+1)) (by positivity)] with j hj
  intro a Y T ht hY hy
  filter_upwards [hy,ae_restrict_mem measurableSet_Icc] with t heq ht'
  intro l hl hu
  rw [heq]
  refine (hA a hl ⟨ht'.1,ht'.2.trans ht⟩ ⟨hu.1.le,hu.2.le⟩ hν
    (hY t ht').1 (hY t ht').2).trans ?_
  apply (div_le_iff₀ hν).mpr
  have q := (lt_div_iff₀' (by positivity)).mp (hj t ⟨ht'.1,ht'.2.trans (by linarith)⟩)
  linarith only [q,l1_nonneg 6 (F (k j) t) (W t)]
end Glass.TrainMesh12
