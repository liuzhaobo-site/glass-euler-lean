import Bridge12
import Sampling12
open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass.New12

/-- Equality of adjacent differences on a refining grid. -/
def GridTrials : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ c C b₀ H J B : ℝ,
    0 < c ∧ 0 < C ∧ 0 < b₀ ∧ 0 < H ∧ H ≤ C ∧ 0 ≤ B ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ c →
    ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
    ∃ T V : ℝ, 0 < T ∧ T ≤ C*j ∧ 0 < V ∧ V ≤ b ∧
    ∃ (F R : ℕ → Path) (m : ℕ → ℕ) (w e : ℕ → ℝ) (N : ℕ → ℕ),
      ForwardApprox γ T f F ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
      (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ n, SliceEq 1 (R n 0) (const (reference γ))) ∧
      (∀ n, TransportTrial γ H V J (B*V) (reverseError (w n) (N n) (e n)) (reference γ) (R n)) ∧
      (∀ n, Budget 1 T (reference γ) (C*b) (F n) ∧
        EntropyBudget γ 1 T (reference γ) (C*j*b^3) (F n) ∧
        StationaryTrace γ (F n T) ∧ StationaryTrace γ (R n H) ∧
        adjacent (midSamples (m n) (entropy γ ∘ R n H)) =
          adjacent (midSamples (m n) (entropy γ ∘ F n T))) ∧
      (∀ n, 0 < m n) ∧ Tendsto m atTop atTop

theorem trials_of_grid (h : GridTrials) : Trials := by
  intro γ hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨c,C,b₀,H,J,B,hc,hC,hb₀,hH,hHC,hB,trial⟩ := h γ hg
  obtain ⟨r,hr,hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  obtain ⟨s,D,_,hs,hD,_,fin⟩ := reverse_finite hg hp hH J hB
  let L := max C D
  have hCL : C ≤ L := le_max_left _ _
  have hDL : D ≤ L := le_max_right _ _
  have hL := hC.trans_le hCL
  refine ⟨c,C,min b₀ (min s (r/L)),H,J,B,hc,hC,by positivity,hH,hHC,hB,?_⟩
  intro b hb hb' j hj hjb f hf
  simp only [le_min_iff] at hb'
  obtain ⟨T,V,hT,hTC,hV,hVb,F,R,m,w,e,N,hF,hw,hN,he,he',h₀,hR,hm,hpos,hlim⟩ :=
    trial b hb hb'.1 j hj hjb f hf
  have hsub := (closedBall_subset_closedBall (x := reference γ)
    ((le_div_iff₀' hL).mp hb'.2.2)).trans hphys
  obtain ⟨_,_,Hfin⟩ := fin V ⟨hV,hVb.trans hb'.2.1⟩
  have hf' (n : ℕ) := (budget_mono (hm n).1
    (mul_le_mul_of_nonneg_right hCL hb.le)).2 T (right_mem_Icc.mpr hT.le)
  have hr' (n : ℕ) : Near 1 (reference γ) (L*b) (R n H) := by
    have hn : 0 ≤ reverseError (w n) (N n) (e n) := by
      have := he n
      unfold reverseError
      positivity
    have hnr := (Hfin hn (hR n)).1 H (right_mem_Icc.mpr hH.le)
    exact ⟨hnr.1,hnr.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul hDL hVb hV.le hL.le))⟩
  obtain ⟨P,Q,hmatch,ha,hq⟩ := sampled_contacts (f := fun n => F n T) (g := fun n => R n H)
    hg (mul_pos hL hb) hsub hpos hlim hf' hr' (fun n => (hm n).2.2.1)
      (fun n => (hm n).2.2.2.1) (fun n => (hm n).2.2.2.2)
  exact ⟨T,V,hT,hTC,hV,hVb,F,R,P,Q,w,e,N,hF,hw,hN,he,he',h₀,hR,
    fun n => ⟨(hm n).1,(hm n).2.1,hmatch n⟩,ha,hq⟩

theorem all_from_grid (h : GridTrials) :
    TerminationTarget ∧ UniformLocalTarget12 ∧ GlobalTarget :=
  all_from_trials (trials_of_grid h)

end Glass.New12
