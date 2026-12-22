import SpeedBand12
import Paper.Sections.SliceLimit

open MeasureTheory Set Filter Metric Real
open scoped NNReal
namespace Glass.New12

/-- A visible right-moving pressure front. Coordinates on a translated interval.
The rear band is needed only in a fixed window. -/
def Visible (q : State → ℝ) (L w b r X : ℝ) (u : Profile) : Prop :=
  X ∈ Icc 0 L ∧ Integrable u (dx L) ∧
  ∀ᵐ x ∂dx L, (X < x → |q (u x)| ≤ r) ∧
    (x < X → X-x < w → |q (u x) - b| ≤ r)

variable {q : State → ℝ} {L w b r X Y : ℝ} {u v : Profile} {K : ℝ≥0}

private theorem visible_ordered (hq : LipschitzWith K q) (hw : 0 ≤ w)
    (hu : Visible q L w b r X u) (hv : Visible q L w b r Y v) (hxy : X ≤ Y) :
    min w (Y-X)*(b-2*r) ≤ K*l1 L u v := by
  let a := max X (Y-w)
  have hay : a ≤ Y := max_le hxy (sub_le_self _ hw)
  have hs : Ioo a Y ⊆ Ioo (0:ℝ) L := Ioo_subset_Ioo
    (hu.1.1.trans (le_max_left _ _)) hv.1.2
  have hi : IntegrableOn (fun x => (K:ℝ)*‖u x-v x‖) (Ioo 0 L) :=
    (hu.2.1.sub hv.2.1).norm.const_mul _
  have ha : ∀ᵐ x ∂volume.restrict (Ioo a Y), b-2*r ≤ (K:ℝ)*‖u x-v x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hs hu.2.2,
      ae_restrict_of_ae_restrict_of_subset hs hv.2.2] with x hx h₁ h₂
    obtain ⟨hX,hY⟩ := max_lt_iff.mp hx.1
    have hd := hq.dist_le_mul (u x) (v x)
    rw [Real.dist_eq,dist_eq_norm] at hd
    linarith only [(abs_le.mp (h₁.1 hX)).2,
      (abs_le.mp (h₂.2 hx.2 (by linarith only [hY]))).1,(abs_le.mp hd).1]
  have hc : IntegrableOn (fun _ : ℝ => b-2*r) (Ioo a Y) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have h := (integral_mono_ae hc (hi.mono_set hs) ha).trans
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ hx => hs hx))
  rw [setIntegral_const,Real.volume_real_Ioo_of_le hay,smul_eq_mul,integral_const_mul] at h
  have he : Y-a = min w (Y-X) := by
    unfold a
    rcases le_total X (Y-w) with h|h
    · rw [max_eq_right h,min_eq_left (by linarith)]; ring
    · rw [max_eq_left h,min_eq_right (by linarith)]
  rw [he] at h
  exact h

theorem visible_distance (hq : LipschitzWith K q) (hw : 0 ≤ w)
    (hu : Visible q L w b r X u) (hv : Visible q L w b r Y v) :
    min w |X-Y| * (b-2*r) ≤ K*l1 L u v := by
  rcases le_total X Y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact visible_ordered hq hw hu hv h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),l1_swap]
    exact visible_ordered hq hw hv hu h

theorem visible_convergence (hq : LipschitzWith K q) (hw : 0 < w) (hb : 2*r < b)
    {T : ℝ} {U : ℕ → Path} {V : Path} {A : ℕ → ℝ → ℝ} {B : ℝ → ℝ}
    (hu : ∀ n, ∀ t ∈ Icc 0 T, Visible q L w b r (A n t) (U n t))
    (hv : ∀ t ∈ Icc 0 T, Visible q L w b r (B t) (V t))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (U n t) (V t) < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, |A n t-B t| < ε := by
  intro ε he
  have hp := sub_pos.mpr hb
  have hd : 0 < (K:ℝ)+1 := by positivity
  filter_upwards [hl (min w ε*(b-2*r)/(K+1)) (by positivity)] with n hn
  intro t ht
  have h := visible_distance hq hw.le (hu n t ht) (hv t ht)
  have h' := (mul_lt_mul_iff_left₀ hp).mp
    ((h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (l1_nonneg _ _ _))).trans_lt ((lt_div_iff₀' hd).mp (hn t ht)))
  exact (min_lt_iff.mp h').resolve_left (not_lt.mpr (min_le_left _ _)) |>.trans_le (min_le_right _ _)


/-- Uniform for profiles near a given constant, with no global regularity
claim about the logarithm outside the physical region. -/
theorem physical_distance {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {L w b r X Y : ℝ} {u v : Profile},
      0 ≤ w → Near L p ρ u → Near L p ρ v →
      Visible (fun z => log (pressure γ z)) L w b r X u →
      Visible (fun z => log (pressure γ z)) L w b r Y v →
      min w |X-Y| * (b-2*r) ≤ C*l1 L u v := by
  have hd : ContDiffAt ℝ 1 (fun z => log (pressure γ z)) p :=
    ((((pressure_smooth γ).log fun _ h => h.2.ne').contDiffAt
      ((physical_open hg).mem_nhds hp))).of_le (by simp)
  obtain ⟨K,U,hU,hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨ρ,hρ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨E,hE,he⟩ := hK.extend_real
  refine ⟨ρ,K+1,hρ,by positivity,?_⟩
  intro L w b r X Y u v hw hu hv h₁ h₂
  have changeQ {f : Profile} {a : ℝ} (hf : Near L p ρ f)
      (h : Visible (fun z => log (pressure γ z)) L w b r a f) : Visible E L w b r a f := by
    refine ⟨h.1,h.2.1,?_⟩
    filter_upwards [near_ae hρ.le hf,h.2.2] with x hx h'
    rw [← he (hsub (show f x ∈ closedBall p ρ by rwa [mem_closedBall,dist_eq_norm]))]
    exact h'
  exact (visible_distance hE hw (changeQ hu h₁) (changeQ hv h₂)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (l1_nonneg _ _ _))

end Glass.New12
open scoped Topology
namespace Glass.New12

/-- No jump, front position, or trace of the limiting profile is assumed. -/
theorem physical_path_limit {γ : ℝ} {p : State} (hg : 1 < γ) (hp : Physical γ p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {L w b r T : ℝ} {U : ℕ → Path} {V : Path} {A : ℕ → ℝ → ℝ},
      0 < w → 2*r < b →
      (∀ t ∈ Icc 0 T, Integrable (V t) (dx L)) →
      (∀ n, ∀ t ∈ Icc 0 T, Near L p ρ (U n t) ∧
        Visible (fun z => log (pressure γ z)) L w b r (A n t) (U n t)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 L (U n t) (V t) < ε) →
      ∃ B : ℝ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ t ∈ Icc 0 T, |A n t-B t| < ε := by
  classical
  obtain ⟨ρ,C,hρ,hC,cmp⟩ := physical_distance hg hp
  refine ⟨ρ,hρ,?_⟩
  intro L w b r T U V A hw hb hi hv hl
  have hgap := sub_pos.mpr hb
  have hc (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ t ∈ Icc 0 T, |A m t - A n t| < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hl (min w ε*(b-2*r)/C/2) (by positivity))
    refine ⟨N,?_⟩
    intro m hm n hn t ht
    have h := cmp hw.le (hv m t ht).1 (hv n t ht).1 (hv m t ht).2 (hv n t ht).2
    have bound := l1_tri (hv m t ht).1.1 (hi t ht) (hv n t ht).1.1
    rw [l1_swap L (V t)] at bound
    have h' : l1 L (U m t) (U n t) < min w ε*(b-2*r)/C := by
      linarith only [bound,hN m hm t ht,hN n hn t ht]
    have h'' := (mul_lt_mul_iff_left₀ hgap).mp (h.trans_lt ((lt_div_iff₀' hC).mp h'))
    exact ((min_lt_iff.mp h'').resolve_left (not_lt.mpr (min_le_left _ _))).trans_le
      (min_le_right _ _)
  have hlim (t : ℝ) : ∃ y : ℝ, t ∈ Icc 0 T → Tendsto (fun n => A n t) atTop (𝓝 y) := by
    by_cases ht : t ∈ Icc 0 T
    · have hh : CauchySeq (fun n => A n t) := by
        refine Metric.cauchySeq_iff.mpr ?_
        intro ε he
        obtain ⟨N,hN⟩ := hc ε he
        exact ⟨N,fun m hm n hn => by rw [Real.dist_eq]; exact hN m hm n hn t ht⟩
      obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hh
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose B hB using hlim
  refine ⟨B,?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro t ht
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  exact le_of_tendsto ((tendsto_const_nhds (x := A m t)).sub (hB t ht)).abs
    ((eventually_ge_atTop N).mono fun n hn => (hN m hm n hn t ht).le)

end Glass.New12

