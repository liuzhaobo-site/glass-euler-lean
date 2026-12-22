import JumpFront12
import DirGain12

/-! Normalized test functions for the two directional derivatives
at one moving tangent. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Glass.JumpSign12
open New12 EntropyLocal12
variable {γ L T ρ s : ℝ} {u v p : State} {U : Path} {φ : Test} {z : Plane}

def atomTest (z : Plane) (φ : Test) (r : ℝ) :=
  cropTest (z.1-r) (z.2-r) (φ ∘ dilateMap r⁻¹)

theorem atom_test (hz : z ∈ strip L T) (hφ : IsTest 2 2 φ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsTest L T (atomTest z φ r) ∧
      Function.support (atomTest z φ r) ⊆ closedBall z r ∧
      ∀ (U : Path) (E Q : State → ℝ),
      weak 2 2 (zoom U z r) E Q φ = r⁻¹ * weak L T U E Q (atomTest z φ r) := by
  obtain ⟨⟨ht,ht'⟩,hx,hx'⟩ := hz
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht')),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx'))] with r hr ha hb hc hd
  change 0 < r at hr
  have ha' : 0 ≤ z.1-r := (sub_pos.mpr ha).le
  have hb' : 0 ≤ z.2-r := (sub_pos.mpr hb).le
  have hc' : z.1-r+2*r ≤ T := by change r < T-z.1 at hc; linarith
  have hd' : z.2-r+2*r ≤ L := by change r < L-z.2 at hd; linarith
  have he : r⁻¹ * (2*r) = 2 := by field_simp
  have hi := inv_pos.mpr hr
  have hφ' : IsTest (r⁻¹*(2*r)) (r⁻¹*(2*r)) φ := by simpa only [he] using hφ
  have hh := dilate_test hi hφ'
  obtain ⟨h₁,h₂,h₃⟩ := crop_test hh (z.1-r) (z.2-r)
  have hsub : cropRect (z.1-r) (z.2-r) (2*r) (2*r) ⊆ strip L T :=
    Set.prod_mono (Ioo_subset_Ioo ha' hc') (Ioo_subset_Ioo hb' hd')
  refine ⟨⟨h₁,h₂,h₃.trans hsub⟩,?_,?_⟩
  · intro y hy
    obtain ⟨⟨hl,hr⟩,hu,hv⟩ := h₃ (subset_tsupport _ hy)
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le]
    constructor <;> constructor <;> linarith only [hl,hr,hu,hv]
  · intro U E Q
    have h := dilate_weak hi (crop U (z.1-r) (z.2-r)) E Q hφ'
    rw [he,crop_weak ha' hb' hc' hd' hh] at h
    exact h

theorem atom_limit_derivs (hg : 1 < γ) (hu : Admissible γ L T U)
    (hb : Budget L T p ρ U) (hz : z ∈ strip L T)
    (ht : Tangent U z (frontPath s (1-s) u v)) (hφ : IsTest 2 2 φ) :
    let I := ∫ t in Ioo (0:ℝ) 2, φ (t,1-s+s*t)
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧
      Tendsto (fun n => (r n)⁻¹ * derivTest L T (entField γ U) (1,0) (atomTest z φ (r n)))
        atTop (𝓝 ((-s * (entropy γ v - entropy γ u)) * I)) ∧
      Tendsto (fun n => (r n)⁻¹ * derivTest L T (logP γ U) (0,1) (atomTest z φ (r n)))
        atTop (𝓝 ((Real.log (pressure γ v) - Real.log (pressure γ u)) * I)) := by
  intro I
  obtain ⟨K,hc,hk,hmem⟩ := hu.2.1
  obtain ⟨r,hr,ha⟩ := TendstoInMeasure.exists_seq_tendsto_ae' ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr.eventually (zoom_good hu hb hz hmem))
  let V := fun n : ℕ => zoom U z (r (n+m))
  have hv (n : ℕ) : Admissible γ 2 2 (V n) := (hm (n+m) (Nat.le_add_left _ _)).1
  let W := frontPath s (1-s) u v
  have ht' : ∀ᵐ y ∂volume.restrict (strip 2 2),
      Tendsto (fun n => V n y.1 y.2) atTop (𝓝 (W y.1 y.2)) := by
    filter_upwards [ha] with y hy
    exact hy.comp (tendsto_add_atTop_nat m)
  have hlim {E Q : State → ℝ} := weak_limit_ae (E := E) (Q := Q) (V := V) hg hc hk hv
    (fun n => (hm (n+m) (Nat.le_add_left _ _)).2.2)
    (fun n => (hm (n+m) (Nat.le_add_left _ _)).2.1.1) ht'
  have he : ContDiffOn ℝ ∞ (fun u => Real.log (pressure γ u)) {u | Physical γ u} :=
    (pressure_smooth γ).log (fun _ h => h.2.ne')
  have h₁ := (hlim (entropy_smooth hg) (continuousOn_const (c := (0:ℝ))) hφ).neg
  have h₂ := (hlim (contDiffOn_const (c := (0:ℝ))) he.continuousOn hφ).neg
  have hpos : (0:ℝ) < 2 := by norm_num
  unfold W at h₁ h₂
  rw [front_weak hpos hpos hφ,const_zero hφ,zero_add] at h₁ h₂
  have hh : Tendsto (fun n => r (n+m)) atTop (𝓝[>] 0) := hr.comp (tendsto_add_atTop_nat m)
  refine ⟨fun n => r (n+m),hh,?_,?_⟩
  · have hd := (h₁.congr' (f₂:=fun n =>
        (r (n+m))⁻¹ * derivTest L T (entField γ U) (1,0) (atomTest z φ (r (n+m)))) (by
      filter_upwards [hh.eventually (atom_test hz hφ)] with n hn
      unfold V
      rw [hn.2.2]
      simp [weak,derivTest,entField]))
    convert hd using 2
    unfold I
    ring
  · have hd := (h₂.congr' (f₂:=fun n =>
        (r (n+m))⁻¹ * derivTest L T (logP γ U) (0,1) (atomTest z φ (r (n+m)))) (by
      filter_upwards [hh.eventually (atom_test hz hφ)] with n hn
      unfold V
      rw [hn.2.2]
      simp [weak,derivTest,logP]))
    convert hd using 2
    unfold I
    ring

end Glass.JumpSign12

