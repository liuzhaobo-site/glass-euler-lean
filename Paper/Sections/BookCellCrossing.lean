import Paper.Sections.DesignatedBirth
import Paper.Sections.PrincipalFactors
import Paper.Sections.PrincipalWindow

/-! §9.2. Only the designated allocation on the overlap is left to the
row solver. The geometry follows from the hit, and the mass bounds follow
from Lemma 8.1, including for a target of initial mass zero. -/
open Set MeasureTheory Filter Real
namespace Glass

variable {γ h A e u v H w c τ C K V : ℝ} {φ B : ℝ → ℝ}
    {ι κ ν : Type} {a : TrialBand ι .a H} {d : TrialBand κ .d H}
    {k : TrialBand ν .k H} {P : ℝ → ℝ → CrossingBook ι κ ν}
    {l : ι} {i : κ}

/-- The contribution of a single designated pair is dominated in integral
by the entire stationary source. This contains no bounds on leaf masses. -/
def CellAllocation (γ h A H w c : ℝ) (φ X Y ma md B : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H),
    ∃ F : ℝ → ℝ, Integrable F ∧ (∫ x, F x) ≤ B t ∧
      ∀ᵐ x, 0 ≤ F x ∧ (|x-c| < w/2 →
        leafShape φ (w^5) (x-X t)*leafShape φ (w^5) (x-Y t) ≠ 0 →
        DesignatedRow γ h A (ma t) (md t) (leafShape φ (w^5) (x-X t))
          (leafShape φ (w^5) (x-Y t)) (F x))

theorem cell_crossing_of_hit
    (ha : AcousticBand H (-1) (a.X l)) (hd : AcousticBand H 1 (d.X i))
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : 512 ≤ H)
    (ht : τ ∈ Icc 0 H) (ht' : |τ-H/2| ≤ 200) (hx : a.X l τ = c) (hy : d.X i τ = c)
    (hm : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      e*u ≤ a.m l t ∧ e*v ≤ d.m i t ∧ d.m i t ≤ 1/2)
    (hs : CellAllocation γ h A H w c φ (a.X l) (d.X i) (a.m l) (d.m i) B) :
    CellCrossing γ h A e u v H (w^5) (w^5) w c τ φ (a.X l) (d.X i) (a.m l) (d.m i) B := by
  have hH' := ht.1.trans ht.2
  have hf : d.X i H ≤ c-w := by
    linarith [(acoustic_secants (d.lip i) hd ht (right_mem_Icc.mpr hH') ht.2).2,
      (abs_le.mp ht').2,hw.2]
  obtain ⟨hx',hy',h₀,h₁,hr⟩ := principal_passage (a.lip l) (d.lip i) ha hd ht hw.1
    (by linarith [hw.2]) (by linarith [hw.2,(abs_le.mp ht').1]) (hitUpdate_fixed.mpr hx) hy hf
  have hsub : uIcc 0 H ⊆ Icc 0 H := by rw [uIcc_of_le hH']
  refine ⟨ht,hx,hy,hx',hy'.antitoneOn,((a.lip l).mono hsub).absolutelyContinuousOnInterval,
    ((d.lip i).mono hsub).absolutelyContinuousOnInterval,acoustic_relative ha hd,h₀,h₁,hr,?_⟩
  filter_upwards [hm,hs] with t hv hs'
  exact ⟨hv.1,hv.2.1,hv.2.2,hs'⟩

variable [Fintype ι] [Fintype κ] [Fintype ν]

theorem TotalStrength.cell_d_upper (hs : TotalStrength a d k P C K V)
    (hv : 2*V ≤ 1/2) (i : κ) {t : ℝ} (ht : t ∈ Icc 0 H) : d.m i t ≤ 1/2 := by
  have hH : H ∈ Icc 0 H := right_mem_Icc.mpr (ht.1.trans ht.2)
  exact ((d.running hH i).2 t ht).trans ((Finset.single_le_sum
    (fun j _ => (d.running hH j).1) (Finset.mem_univ i)).trans (hs.bands.td.trans hv))

theorem TotalStrength.cell_masses (hs : TotalStrength a d k P C K V)
    (hv : 2*V ≤ 1/2) (l : ι) (i : κ)
    (hn : ∀ s ∈ Icc 0 H, ∀ᵐ x, ∀ r, (P s x).payer r ≠ l) {t : ℝ} (ht : t ∈ Icc 0 H) :
    exp (-(K*V))*a.m l 0 ≤ a.m l t ∧ exp (-(K*V))*d.m i 0 ≤ d.m i t ∧ d.m i t ≤ 1/2 :=
  ⟨(hs.principalA l 0 t le_rfl ht.1 ht.2).2 hn,
    (hs.principalD i 0 t le_rfl ht.1 ht.2).2,hs.cell_d_upper hv i ht⟩

theorem TotalStrength.cell_crossing (hs : TotalStrength a d k P C K V)
    (hv : 2*V ≤ 1/2) (hn : ∀ s ∈ Icc 0 H, ∀ᵐ x, ∀ r, (P s x).payer r ≠ l)
    (ha : AcousticBand H (-1) (a.X l)) (hd : AcousticBand H 1 (d.X i))
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : 512 ≤ H)
    (ht : τ ∈ Icc 0 H) (ht' : |τ-H/2| ≤ 200) (hx : a.X l τ = c) (hy : d.X i τ = c)
    (hr : CellAllocation γ h A H w c φ (a.X l) (d.X i) (a.m l) (d.m i) B) :
    CellCrossing γ h A (exp (-(K*V))) (a.m l 0) (d.m i 0) H (w^5) (w^5) w c τ φ
      (a.X l) (d.X i) (a.m l) (d.m i) B :=
  cell_crossing_of_hit ha hd hw hH ht ht' hx hy
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht => hs.cell_masses hv l i hn ht) hr

/-- A.e. routing only excludes actual payments. A zero entry may carry
an arbitrary payer outside an active cell. -/
theorem TotalStrength.cell_crossing_ae (hs : TotalStrength a d k P C K V)
    (hf : PrincipalFactors a d P K V) (hv : 2*V ≤ 1/2)
    (hn : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, (P s x).charge l = 0)
    (ha : AcousticBand H (-1) (a.X l)) (hd : AcousticBand H 1 (d.X i))
    (hw : w ∈ Ioc (0:ℝ) (1/16)) (hH : 512 ≤ H)
    (ht : τ ∈ Icc 0 H) (ht' : |τ-H/2| ≤ 200) (hx : a.X l τ = c) (hy : d.X i τ = c)
    (hr : CellAllocation γ h A H w c φ (a.X l) (d.X i) (a.m l) (d.m i) B) :
    CellCrossing γ h A (exp (-(K*V))) (a.m l 0) (d.m i 0) H (w^5) (w^5) w c τ φ
      (a.X l) (d.X i) (a.m l) (d.m i) B := by
  refine cell_crossing_of_hit ha hd hw hH ht ht' hx hy ?_ hr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨(hf.1 l 0 t le_rfl ht.1 ht.2).2 hn,
    (hs.principalD i 0 t le_rfl ht.1 ht.2).2,hs.cell_d_upper hv i ht⟩

end Glass
