import Paper.Sections.SourcePrimitives
import Paper.Sections.RateBudget

/-! §9.3. Spatial primitives for the entire source, retaining V. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}


theorem source_cost {V ω M A B C : ℝ} (hv : V ∈ Icc (0:ℝ) 1)
    (hw : ω ∈ Ioc (0:ℝ) (1/16)) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    A*√ω*V^2 + B*ω*V^3 + C*V*M^2 ≤ (A+B+C)*V*(√ω+M^2) := by
  have hw' := hw.1
  have hv' := hv.1
  have h₁ : V^2 ≤ V := by nlinarith [hv.2]
  have h₂ : V^3 ≤ V := by nlinarith [mul_le_mul_of_nonneg_right h₁ hv']
  have h₃ : ω ≤ √ω := Real.le_sqrt_of_sq_le (by nlinarith [hw.2])
  calc
    _ ≤ A*√ω*V + B*√ω*V + C*V*M^2 := by gcongr
    _ ≤ _ := by
      rw [show (A+B+C)*V*(√ω+M^2) = A*√ω*V + B*√ω*V + C*V*M^2 +
        (C*V*√ω+(A+B)*V*M^2) by ring]
      exact le_add_of_nonneg_right (by positivity)

theorem source_budget (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) ≃ ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → MeshSchedule J tag W F r i y O S φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalMotion γ F S → MeshRows γ F H₀ r tag i S →
      F.update J c b = z → F.Observables γ →
      (∀ t ∈ Icc 0 H, (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      ∃ G : ℝ → ℝ, IntegrableOn G (Ioo 0 H) ∧
        (∫ t in Ioo 0 H, G t) ≤ K*bandsMass F.a F.d F.k 0*trialError c b n N ∧
        ∀ᵐ t ∂dx H, PrimitiveBound (runSource γ F H₀ S t) (G t) := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨α,A,hα,hA,ha⟩ := moved_budget hg hH' hc
  obtain ⟨β,B,hβ,hB,hd⟩ := cut_transport_budget hg hH' hc
  obtain ⟨ε,c₁,C,hε,hc₁,hC,hr⟩ := rate_budget hg hH hc hφ
  refine ⟨min (min α β) (min ε (1/11)),min c₁ 1,A+B+C,by positivity,by positivity,by positivity,?_⟩
  intro b hb c hc' n
  obtain ⟨hab,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨ha',hd'⟩ := le_min_iff.mp hab
  obtain ⟨he',h₁⟩ := le_min_iff.mp hb'
  obtain ⟨hc₁',hc₂⟩ := le_min_iff.mp hc'.2
  filter_upwards [eventually_gt_atTop 0,hr b ⟨hb.1,he'⟩ c ⟨hc'.1,hc₁'⟩ n] with N hN he
  intro κ ν _ _ L J tag F W z r i y O w S _ hv hm hseed hw hs ht hu hz ho hvel
  have hsign := fun t h => And.intro
    (fun l => le_trans (by norm_num : (0:ℝ) ≤ 1/2) ((hvel t h).1 l).1) (hvel t h).2
  have hplan := hm.mesh.plan (F.fixed z hseed.initial hz).1
  obtain ⟨D,hi,hD,hmove⟩ := ha b ⟨hb.1,ha'⟩ c ⟨hc'.1,hc₂⟩ hv hsign hplan hs S
  obtain ⟨E,hj,hE,hcut⟩ := hd b ⟨hb.1,hd'⟩ c ⟨hc'.1,hc₂⟩ hv hsign hφ hN
    hm.mesh.small (fun l => (hm.mesh.left l).2) hs
  obtain ⟨hk,hR⟩ := he hv hm hseed hw hs ht hu hz ho hvel
  obtain ⟨G,hG,hg',hsrc⟩ := source_primitives (F := F) hv.motion hi hj hmove
    (fun t h => (hcut t h).2) hk
  have h₀ := (hv.init.bounds ⟨hb.1.le,by linarith⟩ hc₂).2
  norm_num at h₀
  have h := left_mem_Icc.mpr hH'
  have hV : bandsMass F.a F.d F.k 0 ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg (add_nonneg (F.a.nonneg_total h) (F.d.nonneg_total h)) (F.k.nonneg_total h),
      h₀.trans (by linarith)⟩
  exact ⟨G,hG,hg'.trans_le ((add_le_add (add_le_add hD hE) hR).trans
    (source_cost hV hm.mesh.small hA hB hC)),hsrc⟩

end Glass
