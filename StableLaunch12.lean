import JointStability12
import GeneratedLimit12

/-! From uniqueness in the generated class to the parameterized marker
update. The initial datum is compared on all six units. -/
noncomputable section
open Set Real Filter MeasureTheory Metric
open scoped Topology
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {A : Type*} [TopologicalSpace A] {γ ε D C B L R Z J c b : ℝ} {K : Set Point}
  {n : ℕ} {w : Fin n → ℝ} {z : ↥(offsets n)} {f : Profile}

theorem OffsetLeg.generated (p : OffsetLeg γ ε D C B L R Z J c b K w z f)
    (hB : 0 < B) (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hf : Near 1 (reference γ) (c*b) f) :
    Generated γ ε C B L R c b K n p.W := by
  have hV : B*initialSize (reference γ) f ≤ B*b :=
    (mul_le_mul_of_nonneg_left (exact_initial_size (mul_nonneg hc hb) hf).2.1 hB.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb hc') hB.le)
  obtain ⟨F,X,k,hk,hpass,_,hlim⟩ := p.sequence
  intro N τ hτ
  obtain ⟨i,hi,ht⟩ := ((hk.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (hlim _ hτ)).exists
  exact ⟨k i,p.data,_,F (k i),X (k i),hi,hV,hpass _,ht⟩

theorem offset_stable (hg : 1 < γ) (hk : IsCompact K) (hB : 0 < B) :
    ∃ α : ℝ, 0 < α ∧
    ∀ {c b ε D C L R Z J : ℝ} {n : ℕ},
      0 < b → b ≤ α → 0 ≤ c → c ≤ 1 → Identified γ ε C B L R c b K n →
      ∀ s : OffsetSolver γ ε D C B L R Z J c b K n, s.Stable := by
  obtain ⟨α,hα,stable⟩ := generated_stability hg hk hB
  refine ⟨α,hα,?_⟩
  intro c b ε D C L R Z J n hb hb' hc hc' ident s a τ hτ
  let p (d : Start γ c b n) := s.solve d.w d.z d.f d.nn d.mass d.near
  have hw (d : Start γ c b n) : Generated γ ε C B L R c b K n (s.W d) :=
    (p d).generated hB hb.le hc hc' d.near
  obtain ⟨δ,hδ,H⟩ := stable hb hb' ident (s.W a) (p a).admissible (p a).integrable (hw a) τ hτ
  exact ⟨δ,hδ,fun d => H (s.W d) (p d).integrable (hw d)⟩

theorem param_of_identified (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ α C B L R Z J : ℝ, 0 < α ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 1 ≤ R ∧ 0 < Z ∧
      0 < J ∧ R = scale C D L B ∧
      ∀ {A : Type*} [TopologicalSpace A] {n : ℕ} {c b : ℝ},
      0 < n → 0 < b → b ≤ c → c ≤ α →
      Identified γ ε C B L R c b K n →
      Relay12.ParamLaunch A γ Z (Passage.recordScale γ L B C R) c b n := by
  obtain ⟨α,C,B,L,R,Z,J,hα,hC,hB,hL,hR,hZ,hJ,hr,go⟩ := offset_exists H hk
  obtain ⟨β,δ,hβ,hδ,hδ',g⟩ := param_of_joint (Z := Z) H hk hC hB hL hR hJ hr
  obtain ⟨t,ht,stable⟩ := offset_stable H.gas hk hB
  obtain ⟨s,hs,_,hsmall⟩ := launch_scales H.lip.1 (zero_lt_one.trans_le hR) hJ
  refine ⟨min α (min β (min δ (min s t))),C,B,L,R,Z,J,by positivity,hC,hB,hL,hR,hZ,hJ,hr,?_⟩
  intro A inst n c b hn hb hbc hc ident
  simp only [le_min_iff] at hc
  have hc' := hc.2.2.1.trans hδ'
  let solver : OffsetSolver γ ε D C B L R Z J c b K n :=
    ⟨fun w z f hw hm hf => Classical.choice (go w z f hb (hbc.trans hc.1) hbc
      hc' (hsmall hb hbc hc.2.2.2.1).1 hf hw hm)⟩
  exact g hn hb (hbc.trans hc.2.1) hbc hc.2.2.1
    (solver.joint H.gas hk hb.le (hbc.trans hc') hc'
      (stable hb (hbc.trans hc.2.2.2.2) (hb.le.trans hbc) hc' ident solver))

end Glass.TrainMesh12
