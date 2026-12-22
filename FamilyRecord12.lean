import TrainFamily12
import SelfFive12
import LocalFive12
import RecordOffset12
import MarkBudget12
import LaunchScale12
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ ε D C B L R Z J : ℝ} {K : Set Point}

theorem family_marked (H : Box γ D ε K) (hk : IsCompact K)
    (hC : 0 < C) (hB : 0 < B) (hL : 0 < L) (hR : 1 ≤ R) (hJ : 0 < J)
    (hscale : R = scale C D L B) :
    ∃ α c₀ : ℝ, 0 < α ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ {n : ℕ} {c b : ℝ} {w : Fin n → ℝ} {f : Profile}
        (p : TrainFamily γ ε D C B L R Z J c b K n w f),
      0 < n → 0 < b → b ≤ α → b ≤ c → c ≤ c₀ → Near 1 (reference γ) (c*b) f →
      (∀ a (δ : ℝ), 0 < δ → ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (0:ℝ) 2,
        l1 6 (p.W a t) (p.W z t) ≤ δ) →
      ∃ (d : TrainData n c b) (U : Path), d.w = w ∧
        Relay12.Leg γ Z d f (fun x => U 6 (x+3)) U ∧
        Trains.Records γ (Passage.recordScale γ L B C R) c b d.w
          (Trains.sal γ (fun x => U 6 (x+3)) - Trains.sal γ f) := by
  have hg := H.gas
  have hD := H.lip.1
  obtain ⟨u,hu,go⟩ := actual_launch hg
  obtain ⟨v,hv,closing⟩ := closing_band hg hD
  obtain ⟨a,ha,hbudget⟩ := Passage.marking_scales H hB hC hL
  obtain ⟨c₀,hc₀,hc₀',hsmall⟩ := launch_scales hD (zero_lt_one.trans_le hR) hJ
  refine ⟨min u (min v a),c₀,by positivity,hc₀,hc₀'.trans (by norm_num),?_⟩
  intro n c b w f p hn hb hb' hbc hc hf hcont
  obtain ⟨hu',hv',ha'⟩ := (and_congr Iff.rfl le_min_iff).mp (le_min_iff.mp hb')
  have hc' : c ≤ 1 := hc.trans (hc₀'.trans (by norm_num))
  have hb₀ : b ≤ 1/1024 := hbc.trans (hc.trans hc₀')
  let r := R*√c*b
  have ⟨_,hband,hbehind,hgap,hwidth⟩ := hsmall hb hbc hc
  have ⟨hM,hOther,hε,hBound,hVisits⟩ := hbudget hb ha' hc'
  have hcr : 0 ≤ c := hb.le.trans hbc
  have hsqrt : c ≤ √c := by nlinarith only [sq_sqrt hcr,sqrt_nonneg c,sqrt_le_one.mpr hc']
  have hrb : b^2 ≤ r := by
    unfold r
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hbc.trans (hsqrt.trans (le_mul_of_one_le_left (sqrt_nonneg c) hR))) hb.le
  have hclose := closing hb hv' hrb hbehind
  obtain ⟨S,hS,hphys,hmem⟩ := p.common_compact hg hk
  obtain ⟨a,s,Y,U,Bsound,hrep,hmark,hoff,_,_,hbound⟩ :=
    go hb hu' hS hphys p.integrable hmem p.clear p.motion p.start hgap hband (hwidth n) hbehind hcont
  have hmark' := thaw hmark
  obtain ⟨F,X,k,hk',hpass,hx,hlim⟩ := p.sequence a
  refine ⟨p.data a,p.U a,p.weights a,p.leg a,?_⟩
  exact record_at_offset H hk hB hC hL hb hb₀ hbc hc' hn hscale hf hM hOther hε hBound hVisits
    hclose (p.admissible a) (p.integrable a) (p.same a) (p.leg a).data (p.motion a) (p.start a)
    hrep hmark' (fun i => (congrFun (p.positions a) i).trans (hoff i).symm)
    hbound hk' hpass hx hlim
end Glass.TrainMesh12

