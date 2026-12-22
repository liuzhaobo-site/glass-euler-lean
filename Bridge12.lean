import NearMatch12
import Main12

open Set Filter MeasureTheory Metric
open scoped Topology
namespace Glass.New12

/-- Finite trials with two separate endpoint errors. -/
def Trials : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ c C b₀ H J B : ℝ,
    0 < c ∧ 0 < C ∧ 0 < b₀ ∧ 0 < H ∧ H ≤ C ∧ 0 ≤ B ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ c →
    ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
    ∃ T V : ℝ, 0 < T ∧ T ≤ C*j ∧ 0 < V ∧ V ≤ b ∧
    ∃ (F R : ℕ → Path) (P Q : ℕ → Profile) (w e : ℕ → ℝ) (N : ℕ → ℕ),
      ForwardApprox γ T f F ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
      (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ n, SliceEq 1 (R n 0) (const (reference γ))) ∧
      (∀ n, TransportTrial γ H V J (B*V) (reverseError (w n) (N n) (e n)) (reference γ) (R n)) ∧
      (∀ n, Budget 1 T (reference γ) (C*b) (F n) ∧
        EntropyBudget γ 1 T (reference γ) (C*j*b^3) (F n) ∧
        Integrable (P n) (dx 1) ∧ Integrable (Q n) (dx 1) ∧ ContactMatch γ 1 (P n) (Q n)) ∧
      Tendsto (fun n => l1 1 (P n) (F n T)) atTop (𝓝 0) ∧
      Tendsto (fun n => l1 1 (Q n) (R n H)) atTop (𝓝 0)

theorem trials_matched (h : Trials) : MatchedControl := by
  intro γ hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨c,C,b₀,H,J,B,hc,hC,hb₀,hH,hHC,hB,trial⟩ := h γ hg
  obtain ⟨r,hr,hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  obtain ⟨s,D,_,hs,hD,_,fin⟩ := reverse_finite hg hp hH J hB
  obtain ⟨t,_,_,ht,_,_,lim⟩ := reverse_limit hg hp hH J hB
  let L := max C D
  have hCL : C ≤ L := le_max_left _ _
  have hDL : D ≤ L := le_max_right _ _
  have hL := hC.trans_le hCL
  refine ⟨c,L,min (min b₀ (r/L)) (min s t),hc,hL,by positivity,?_⟩
  intro b hb hb' j hj hjb f hf
  simp only [le_min_iff] at hb'
  obtain ⟨T,V,hT,hTC,hV,hVb,F,R,P,Q,w,e,N,hF,hw,hN,he,he',h₀,hR,hm,ha,hq⟩ :=
    trial b hb hb'.1.1 j hj hjb f hf
  have hsub := (closedBall_subset_closedBall (x := reference γ)
    ((le_div_iff₀' hL).mp hb'.1.2)).trans hphys
  have hlim := lim V ⟨hV,hVb.trans hb'.2.2⟩ hw hN he he' h₀ hR
  obtain ⟨_,_,Hfin⟩ := fin V ⟨hV,hVb.trans hb'.2.1⟩
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hJ := le_mul_of_one_le_right hL.le hj'
  refine ⟨T,H,hT,hH,hTC.trans (mul_le_mul_of_nonneg_right hCL (Nat.cast_nonneg j)),
    hHC.trans hCL,near_match_from_reverse hg hT hH (mul_pos hL hb) hsub hf.1 hF ?_ ha hq hlim⟩
  intro n
  have hn : 0 ≤ reverseError (w n) (N n) (e n) := by
    have := he n
    unfold reverseError
    positivity
  obtain ⟨hnr,her,_⟩ := Hfin hn (hR n)
  obtain ⟨bf,ef,hpair⟩ := hm n
  refine ⟨budget_mono bf (mul_le_mul_of_nonneg_right hCL hb.le),?_,?_,?_,h₀ n,hpair⟩
  · intro u hu
    exact (ef u hu).mono fun _ hx => hx.trans (by gcongr)
  · intro u hu
    exact ⟨(hnr u hu).1,(hnr u hu).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hDL hVb hV.le hL.le))⟩
  · intro u hu
    exact (her u hu).mono fun _ hx => hx.trans (mul_le_mul (hDL.trans hJ)
      (pow_le_pow_left₀ hV.le hVb 3) (by positivity) (by positivity))

theorem all_from_trials (h : Trials) :
    TerminationTarget ∧ UniformLocalTarget12 ∧ GlobalTarget := by
  have ht := termination_from_unit (unit_of_matched (trials_matched h))
  exact ⟨ht,local_of_termination12 ht constant_control,global_from_termination ht⟩

end Glass.New12
