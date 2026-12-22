import Next.AmbientGlue
import Next.CutoffExtend
import Next.LocalStep
import Next.WedgeUnique

open Set Filter
open scoped Topology
namespace Glass.ForwardGrid

private theorem wedge_projection {d r T : ℝ} (hk : r < d) {p : Tilt.Plane}
    (hp : p ∈ wedge T d r) : p.2 ∈ Icc (1-(T-4)/(d-r)) 1 := by
  have h : 1-p.2 ≤ (T-4)/(d-r) :=
    (le_div_iff₀ (sub_pos.mpr hk)).mpr (by linarith only [hp.2.1, hp.2.2])
  exact ⟨by linarith only [h], hp.1⟩

private theorem closed_wedge_compact {d r : ℝ} (hk : r < d) (T : ℝ) :
    IsCompact (wedge T d r) := by
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) (T-4) ×ˢ Icc (1-(T-4)/(d-r)) 1)).of_isClosed_subset
  · have h₁ : IsClosed {p : Tilt.Plane | p.2 ≤ 1} :=
      isClosed_le continuous_snd continuous_const
    have h₂ : IsClosed {p : Tilt.Plane | 0 ≤ p.1} :=
      isClosed_le continuous_const continuous_fst
    have h₃ : IsClosed {p : Tilt.Plane | p.1 ≤ T-4-(d-r)*(1-p.2)} :=
      isClosed_le continuous_fst (by fun_prop)
    exact h₁.inter (h₂.inter h₃)
  · intro p hp
    exact ⟨⟨hp.2.1, hp.2.2.trans (sub_le_self _ (mul_nonneg
      (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hp.1)))⟩, wedge_projection hk hp⟩

private theorem tilted_of_agree {γ : ℝ} {g : State → State} {F Y : Tilt.Plane → State}
    {K : Set Tilt.Plane} (hu : UniqueDiffOn ℝ K) (hf : ContDiff ℝ 1 F) (he : EqOn F Y K)
    {p : Tilt.Plane} (hp : p ∈ K) (hy : Tilt.TiltedAt γ g Y p) : Tilt.TiltedAt γ g F p := by
  have h : fderiv ℝ F p = fderiv ℝ Y p := by
    rw [← fderivWithin_eq_fderiv (hu p hp) (hf.differentiable one_ne_zero p),
      fderivWithin_congr' he hp,
      fderivWithin_eq_fderiv (hu p hp) (hy.1.differentiableAt one_ne_zero)]
  refine ⟨hf.contDiffAt, ?_⟩
  rw [h, he hp]
  exact hy.2

/-- Attach a new closed layer to an old wedge, retaining the full initial
line and ambient first derivatives at the two ends of the seam. -/
theorem glue_wedge {γ d r T τ : ℝ} {g : State → State}
    {V : ℝ → State} {Y Z : Tilt.Plane → State}
    (hT : 4 < T) (hk : r < d) (ht : 0 < τ)
    (hv : ContDiff ℝ 1 V) (ho : evolves γ d r T g V Y)
    (hn : ∀ p ∈ wedge (T+τ) d r, T-4 ≤ p.1+(d-r)*(1-p.2) →
      Tilt.TiltedAt γ g Z p)
    (he : ∀ p ∈ wedge T d r, p.1+(d-r)*(1-p.2) = T-4 →
      Y p = Z p ∧ fderiv ℝ Y p = fderiv ℝ Z p)
    (hi : ∀ x, (0,x) ∈ wedge (T+τ) d r → T-4 ≤ (d-r)*(1-x) →
      Z (0,x) = V x) :
    ∃ Y', evolves γ d r (T+τ) g V Y' ∧ EqOn Y' Y (wedge T d r) := by
  let B := fun x : ℝ => T-4-(d-r)*(1-x)
  let a := 1-(T-4)/(d-r)
  have ha : a < 1 := sub_lt_self _ (div_pos (sub_pos.mpr hT) (sub_pos.mpr hk))
  have hb : ContDiff ℝ 1 B := by unfold B; fun_prop
  have hinc : wedge T d r ⊆ wedge (T+τ) d r := wedge_mono (le_add_of_nonneg_right ht.le)
  let N := wedge (T+τ) d r ∩ {p : Tilt.Plane | B p.2 ≤ p.1}
  have hN : IsCompact N := (closed_wedge_compact hk (T+τ)).inter_right
    (isClosed_le (hb.continuous.comp continuous_snd) continuous_fst)
  have hn' (p : Tilt.Plane) (hp : p ∈ N) : Tilt.TiltedAt γ g Z p := by
    have h : T-4-(d-r)*(1-p.2) ≤ p.1 := hp.2
    exact hn p hp.1 (by linarith only [h])
  obtain ⟨F,hf,_,hFy⟩ := Tilt.cutoff_extend_near (closed_wedge_compact hk T)
    (fun p hp => (ho.2 p hp).1)
  obtain ⟨G,hg,_,hGz⟩ := Tilt.cutoff_extend_near hN (fun p hp => (hn' p hp).1)
  have hseam (x : ℝ) (hx : x ∈ Icc a 1) :
      F (B x,x) = G (B x,x) ∧ fderiv ℝ F (B x,x) = fderiv ℝ G (B x,x) := by
    have h₁ : 1-x ≤ (T-4)/(d-r) := by
      have h : 1-(T-4)/(d-r) ≤ x := hx.1
      linarith only [h]
    have h₂ := (le_div_iff₀ (sub_pos.mpr hk)).mp h₁
    have h₀ : 0 ≤ B x := by unfold B; linarith only [h₂]
    have hp : (B x,x) ∈ wedge T d r := ⟨hx.2,h₀,le_rfl⟩
    have hq : (B x,x) ∈ N := ⟨hinc hp,show B x ≤ B x from le_rfl⟩
    have h := he _ hp (sub_add_cancel _ _)
    rw [(hFy _ hp).eq_of_nhds,(hGz _ hq).eq_of_nhds,(hFy _ hp).fderiv_eq,
      (hGz _ hq).fderiv_eq]
    exact h
  obtain ⟨H,hH,hl,hr,hstrict⟩ := Tilt.ambient_glue ha hf hg hb hseam
  have hold : EqOn H Y (wedge T d r) := by
    intro p hp
    exact (hl p (wedge_projection hk hp) hp.2.2).trans (hFy p hp).eq_of_nhds
  have hnew (p : Tilt.Plane) (hp : p ∈ wedge (T+τ) d r) : Tilt.TiltedAt γ g H p := by
    rcases le_or_gt p.1 (B p.2) with h | h
    · have hw : p ∈ wedge T d r := ⟨hp.1,hp.2.1,h⟩
      exact tilted_of_agree (wedge_unique hT hk) hH hold hw (ho.2 p hw)
    · have hw : p ∈ N := ⟨hp,h.le⟩
      have hz : H =ᶠ[𝓝 p] Z := (hstrict p h).trans (hGz p hw)
      refine ⟨hH.contDiffAt,?_⟩
      rw [hz.eq_of_nhds,hz.fderiv_eq]
      exact (hn' p hw).2
  have hbase (x : ℝ) (hx : (0,x) ∈ wedge (T+τ) d r) : H (0,x) = V x := by
    rcases le_or_gt 0 (B x) with h | h
    · exact (hold (show (0,x) ∈ wedge T d r from ⟨hx.1,le_rfl,h⟩)).trans (ho.1 x)
    · have hw : (0,x) ∈ N := ⟨hx,h.le⟩
      have hz : T-4 ≤ (d-r)*(1-x) := sub_nonpos.mp h.le
      exact (hr (0,x) h.le).trans ((hGz _ hw).eq_of_nhds.trans (hi x hx hz))
  let Y' := fun p : Tilt.Plane => H p - H (0,p.2) + V p.2
  have hY : ContDiff ℝ 1 Y' :=
    (hH.sub (hH.comp (contDiff_const.prodMk contDiff_snd))).add (hv.comp contDiff_snd)
  have heq : EqOn Y' H (wedge (T+τ) d r) := by
    intro p hp
    have h₀ : (0,p.2) ∈ wedge (T+τ) d r := ⟨hp.1,le_rfl,hp.2.1.trans hp.2.2⟩
    exact (show H p - H (0,p.2) + V p.2 = H p by rw [hbase _ h₀,sub_add_cancel])
  refine ⟨Y',⟨fun x => by simp [Y'], ?_⟩, (heq.mono hinc).trans hold⟩
  intro p hp
  exact tilted_of_agree (wedge_unique (hT.trans (lt_add_of_pos_right T ht)) hk)
    hY heq hp (hnew p hp)

end Glass.ForwardGrid
