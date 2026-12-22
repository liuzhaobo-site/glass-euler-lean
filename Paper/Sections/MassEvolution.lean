import Paper.Sections.MeshSchedule
import Paper.Sections.MeshConclusion

/-! §8.5, §9.3. At a fixed point, mass derivatives have no truncation error. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]


theorem TrialBand.exact_derivative {ι : Type} {j : SpeedBand} {a : TrialBand ι j H}
    {r : ι → ℝ → ℝ} (hh : 0 ≤ H) (hb : a.Balances r)
    (he : ∀ t ∈ Icc 0 H, ∀ l, a.m l t = a.signedMass r l t) (l : ι) :
    ∀ᵐ t ∂dx H, HasDerivAt (a.m l) (r l t) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr (hb.1 l)
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t hd ht
  have ht' : t ∈ uIcc 0 H := by rw [uIcc_of_le hh]; exact Ioo_subset_Icc_self ht
  apply ((hd ht' 0 left_mem_uIcc).const_add (a.m l 0)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact he s hs l

def MassFlow (F : MeshRun (Fin L) κ ν N n H) (t : ℝ) : Prop :=
  (∀ i, HasDerivAt (F.a.m i) (spaceRate F.P (la i) t) t) ∧
  (∀ i, HasDerivAt (F.d.m i) (spaceRate F.P (ld i) t) t) ∧
  ∀ i, HasDerivAt (F.k.m i) (spaceRate F.P (lk i) t) t

theorem mass_evolution (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {F : MeshRun (Fin L) κ ν N n H}
      {z : Slot J (n+1) (Fin (10*N))} {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b → F.Initial J z → F.update J c b = z →
      MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N) →
      ∀ᵐ t ∂dx H, MassFlow F t := by
  obtain ⟨η,hη,hf⟩ := fixed_balances hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min 1 (η/11),by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n J F z y O φ hv hi hz hm
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  have he := (hf (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,by linarith⟩ hv.motion hv.rows
    hv.ba hv.bd hv.bk hv.eq h₀ J (hm.fixed (F.fixed z hi hz).2.1)).1
  exact (ae_all_iff.mpr (TrialBand.exact_derivative hH hv.ba (fun t h => (he t h).1))).and
    ((ae_all_iff.mpr (TrialBand.exact_derivative hH hv.bd (fun t h => (he t h).2.1))).and
      (ae_all_iff.mpr (TrialBand.exact_derivative hH hv.bk (fun t h => (he t h).2.2))))

end Glass
