import UnitSource12
import StableLaunch12
import FiniteCost12
import IssuedParam12

/-! Joint forward trials under estimates exclusively on finite histories.
Both input dimensions vary, and every retained marker record belongs
to the very same issued wave train. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 Launch12 IncidentStrip12 Controlled
open TrainMesh12 Initial12
variable {γ D ε : ℝ} {K₀ : Set Point}

theorem issued_finite (Hbox : Initial12.Box γ D ε K₀) (hk₀ : IsCompact K₀) :
    ∃ (K₁ : Trains.Box) (R₁ C B L R Z J G K s η : ℝ),
      IsCompact K₁ ∧ 0 < R₁ ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 1 ≤ R ∧ 0 < Z ∧
      1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < s ∧ s ≤ 1 ∧ 0 < η ∧
    ∀ {b c : ℝ}, 0 < c → c ≤ η → 0 < b → b ≤ s*c →
      (∀ k < 5, ∃ M : ℝ, 0 < M ∧ UnitEstimate γ b 2 (R₁*(G^k*(c*b/G^5))) K₁ k M) →
    ∀ {A : Type*} [TopologicalSpace A] {n j : ℕ} {f : Profile}
      (u : A → Strengths n) (x : A → Locations j n),
      0 < n → 0 < j → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → Continuous u → Continuous x →
      (∀ a, ‖u a‖ ≤ √c*b) →
      (∃ (M : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
        FiniteEstimate γ ε C B L R c b K₀ n M e) →
      ∃ (y : A → Locations j n) (run : ∀ a, Issued γ b c J G K Z j f (u a) (x a)),
        Continuous y ∧ Continuous (fun a => pairs n γ ((run a).P 5)) ∧
        Continuous (fun a => IncidentStrip12.ent n γ ((run a).P 5)) ∧
        ∀ a, y a = x a → (run a).recorded (Passage.recordScale γ L B C R) := by
  have hg := Hbox.gas
  obtain ⟨β,C,B,L,R,Z,J₀,hβ,hC,hB,hL,hR,hZ,hJ₀,hr,hlaunch⟩ :=
    param_of_identified Hbox hk₀
  obtain ⟨K₁,R₁,J,G,α,hk₁,hR₁,hJ,hG,hα,hfive⟩ := sourced_family hg
  obtain ⟨s,K,hs,hs',hK,hgo⟩ := param_trains hg hG hZ
  refine ⟨K₁,R₁,C,B,L,R,Z,J,G,K,s,min β (min 1 α),hk₁,hR₁,hC,hB,hL,hR,hZ,
    hJ,hG,hK,hs,hs',lt_min hβ (lt_min zero_lt_one hα),?_⟩
  intro b c hc hc' hb hb' hunit A inst n j f u x hn hj hj' hf hu hx ha htrain
  obtain ⟨hcβ,h₀,h₁⟩ : c ≤ β ∧ c ≤ 1 ∧ c ≤ α := by simpa only [le_min_iff] using hc'
  have hbc := hb'.trans (mul_le_of_le_one_left hc.le hs')
  obtain ⟨solver,hsrc,hsol⟩ := hfive hb (hbc.trans h₀) hc h₁
  have ht : solver.Stable A := (hsrc.step hunit).stable
  obtain ⟨M,e,he,est⟩ := htrain
  have launch := hlaunch (A := A) hn hb hbc hcβ (est.identified hg hk₀ he)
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
