import Crop12
import Paper.Sections.StopLength
import Paper.Sections.WeakClosed

/-! Transfer all conservation and entropy inequalities to a tangent
profile at an interior point. A tangent is defined by convergence in
measure of the centred rescalings on a fixed square. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Glass.JumpSign12
open New12

variable {γ L T ρ : ℝ} {p : State} {U W : Path} {z : ℝ × ℝ}

def zoom (U : Path) (z : ℝ × ℝ) (r : ℝ) : Path :=
  dilate r⁻¹ (crop U (z.1-r) (z.2-r))

def Tangent (U : Path) (z : ℝ × ℝ) (W : Path) : Prop :=
  TendstoInMeasure (volume.restrict (strip 2 2))
    (fun r : ℝ => fun y : ℝ × ℝ => zoom U z r y.1 y.2)
    (𝓝[>] 0) (fun y => W y.1 y.2)

def WeakLaws (γ : ℝ) (W : Path) : Prop :=
  (∀ i : Fin 3, ∀ φ, IsTest 2 2 φ →
    weak 2 2 W (fun u => u i) (fun u => flux γ u i) φ = 0) ∧
  ∀ E Q, EntropyPair γ E Q → ∀ φ, IsTest 2 2 φ → (∀ y, 0 ≤ φ y) →
    0 ≤ weak 2 2 W E Q φ

theorem zoom_good (hu : Admissible γ L T U) (hb : Budget L T p ρ U) (hz : z ∈ strip L T)
    {K : Set State} (hk : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Admissible γ 2 2 (zoom U z r) ∧ Budget 2 2 p ρ (zoom U z r) ∧
      ∀ t ∈ Icc (0:ℝ) 2, ∀ᵐ x ∂dx 2, zoom U z r t x ∈ K := by
  obtain ⟨⟨ht,ht'⟩,hx,hx'⟩ := hz
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht')),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx'))] with r hr ha hb' hc hd
  change 0 < r at hr
  have ha' : 0 ≤ z.1-r := (sub_pos.mpr ha).le
  have hb'' : 0 ≤ z.2-r := (sub_pos.mpr hb').le
  have hc' : z.1-r+2*r ≤ T := by change r < T-z.1 at hc; linarith
  have hd' : z.2-r+2*r ≤ L := by change r < L-z.2 at hd; linarith
  have he : r⁻¹ * (2*r) = 2 := by field_simp
  have hi := inv_pos.mpr hr
  have hmem (t : ℝ) (h : t ∈ Icc 0 (r⁻¹*(2*r))) :
      ∀ᵐ x ∂dx (r⁻¹*(2*r)), zoom U z r t x ∈ K := by
    have ht'' : t / r⁻¹ ≤ 2*r := (div_le_iff₀ hi).mpr (by rw [mul_comm]; exact h.2)
    have ht₀ : z.1-r+t/r⁻¹ ∈ Icc 0 T :=
      ⟨add_nonneg ha' (div_nonneg h.1 hi.le), (add_le_add le_rfl ht'').trans hc'⟩
    exact scale_ae (P := fun x => U (z.1-r+t/r⁻¹) (z.2-r+x) ∈ K) hi
      (crop_ae (P := fun x => U (z.1-r+t/r⁻¹) x ∈ K) hb'' hd' (hk _ ht₀))
  have h₁ := dilate_admissible hi (crop_admissible ha' hb'' hc' hd' hu)
  have h₂ := scale_budget hi (crop_budget ha' hb'' hc' hd' hb)
  rw [he] at h₁ h₂ hmem
  exact ⟨h₁,h₂,hmem⟩

theorem tangent_laws (hg : 1 < γ) (hu : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hz : z ∈ strip L T) (ht : Tangent U z W) : WeakLaws γ W := by
  obtain ⟨K,hc,hk,hmem⟩ := hu.2.1
  obtain ⟨r,hr,ha⟩ := TendstoInMeasure.exists_seq_tendsto_ae' ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr.eventually (zoom_good hu hb hz hmem))
  let V := fun n : ℕ => zoom U z (r (n+m))
  have hv (n : ℕ) : Admissible γ 2 2 (V n) := (hm (n+m) (Nat.le_add_left _ _)).1
  have ht' : ∀ᵐ y ∂volume.restrict (strip 2 2),
      Tendsto (fun n => V n y.1 y.2) atTop (𝓝 (W y.1 y.2)) := by
    filter_upwards [ha] with y hy
    exact hy.comp (tendsto_add_atTop_nat m)
  have hlim {E Q : State → ℝ} := weak_limit_ae (E := E) (Q := Q) (V := V) hg hc hk hv
    (fun n => (hm (n+m) (Nat.le_add_left _ _)).2.2)
    (fun n => (hm (n+m) (Nat.le_add_left _ _)).2.1.1) ht'
  constructor
  · intro i φ hφ
    have he : ContDiffOn ℝ ∞ (fun u : State => u i) {u | Physical γ u} :=
      (EuclideanSpace.proj i : State →L[ℝ] ℝ).contDiff.contDiffOn
    have hq : ContinuousOn (fun u : State => flux γ u i) {u | Physical γ u} :=
      ((contDiffOn_piLp _).mp (flux_smooth γ) i).continuousOn
    exact tendsto_nhds_unique (hlim he hq hφ)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hv n).2.2.1 i φ hφ).symm))
  intro E Q hp φ hφ hn
  exact ge_of_tendsto (hlim hp.1 hp.2.1.continuousOn hφ)
    (Eventually.of_forall fun n => (hv n).2.2.2 E Q hp φ hφ hn)

end Glass.JumpSign12
