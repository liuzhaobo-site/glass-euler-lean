import ParamStable12
import FromInput12

/-! Parameterized physical runs with all 2j proposed locations left free.
The update is evaluated before any fixed point is selected. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 Launch12 IncidentStrip12
variable {γ Z : ℝ}

def locationHomeo (n j : ℕ) : ↥(blocks n j) ≃ₜ Locations j n where
  toFun x := (positive x,negative x)
  invFun y := ⟨fun i => ((y.1 i).val,(y.2 i).val),fun i _ =>
    ⟨(y.1 i).property,(y.2 i).property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).fst.subtype_mk _
    · exact continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).snd.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

theorem issued_param (hg : 1 < γ) (hZ : 0 < Z) :
    ∃ J G K s η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < s ∧ s ≤ 1 ∧ 0 < η ∧
    ∀ {b c : ℝ}, 0 < c → c ≤ η → 0 < b → b ≤ s*c →
    ∃ solver : FiveSolver γ J G c b,
    ∀ {A : Type*} [TopologicalSpace A] {n j : ℕ} {C : ℝ} {f : Profile}
      (u : A → Strengths n) (x : A → Locations j n),
      0 < n → 0 < j → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → Continuous u → Continuous x →
      (∀ a, ‖u a‖ ≤ √c*b) → ParamLaunch A γ Z C c b n → solver.Stable A →
      ∃ (y : A → Locations j n) (run : ∀ a, Issued γ b c J G K Z j f (u a) (x a)),
        Continuous y ∧ Continuous (fun a => pairs n γ ((run a).P 5)) ∧
        Continuous (fun a => IncidentStrip12.ent n γ ((run a).P 5)) ∧
        ∀ a, y a = x a → (run a).recorded C := by
  obtain ⟨J,G,α,hJ,hG,hα,hfive⟩ := horizontal_family hg
  obtain ⟨s,K,hs,hs',hK,hgo⟩ := param_trains hg hG hZ
  refine ⟨J,G,K,s,min 1 α,hJ,hG,hK,hs,hs',lt_min zero_lt_one hα,?_⟩
  intro b c hc hc' hb hb'
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hc'
  have hb₀ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans h₀)
  obtain ⟨solver,hsol⟩ := hfive hb hb₀ hc h₁
  refine ⟨solver,?_⟩
  intro A inst n j C f u x hn hj hj' hf hu hx ha launch ht
  let e := locationHomeo n j
  obtain ⟨y,g,hy,hg',hrun⟩ := hgo u (fun a => e.symm (x a)) hj hc h₀ hb hb' hj'
    hf hu (e.symm.continuous.comp hx) ha launch
  unfold ParamRun at hrun
  choose L R F M U W hi hF hl hr hl' hr' h hrec using hrun
  have hnear (a : A) : Near 1 (reference γ) (c*b/G^5) (g a) := by
    rw [← hF a]
    exact ((h a).full j le_rfl).norm
  obtain ⟨P,Y,hpairs,hent,hen⟩ := hsol hn ht g hg' hnear
  let run (a : A) : Issued γ b c J G K Z j f (u a) (x a) :=
    ⟨L a,R a,fun i => ⟨hl a i,hl' a i,hr a i,hr' a i⟩,F a,M a,U a,W a,P a,Y a,
      hi a,h a,(hen a).1.trans (hF a).symm,(hen a).2.1,(hen a).2.2.2⟩
  refine ⟨fun a => e (y a),run,e.continuous.comp hy,hpairs,hent,?_⟩
  intro a hfix
  exact hrec a (e.injective (hfix.trans (e.apply_symm_apply _).symm))

end Glass.Green12
