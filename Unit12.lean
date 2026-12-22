import StartRow12
import SlantGain12
import Finish12

/-! Launches for the five unit-length passages. Only the initial front
locations are dilated. The new flight is solved again in physical time. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Glass.Unit12
open New12 Initial12 Evolution12 Interaction12 StartRow12

variable {γ δ D ε C A V M e ρ J R b t : ℝ} {K : Set Point} {a : SlabData}
  {f : Profile} {m : ℕ}

def shrink (a : SlabData) : SlabData := {a with a := fun i => a.a i / 4}

theorem coord (i : Fin a.m) : slabPos (shrink a) 0 i = slabPos a 0 i / 4 := by
  simp [slabPos,shrink]

theorem profile (γ : ℝ) (a : SlabData) :
    slabProfile γ (shrink a) 0 = unit (slabProfile γ a 0) := by
  funext x
  unfold unit slabProfile
  apply congrArg (slabState γ a)
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ,true_and]
  rw [coord (a := a) i,div_le_iff₀' (by norm_num : (0:ℝ) < 4)]
  have right (j : Fin a.m) : j ∈ Finset.univ.filter (fun k : Fin a.m => slabPos a 0 k ≤ 4*x) ↔
      slabPos a 0 j ≤ 4*x := by simp
  exact (right i).symm

/-- A maximal flight for length four would only last up to time two
after a space-time scaling. Re-launch to get the full observation horizon. -/
theorem relaunch (H : Box γ D ε K) (hd : 0 < δ) (h : Start γ (δ/4) 4 K a t)
    (hm : (D+1)*mass a ≤ D*ε) :
    ∃ c v, Start γ δ 1 K c v ∧ mass c = mass a ∧ acoustic c = acoustic a ∧
      slabProfile γ c 0 = unit (slabProfile γ a 0) := by
  have hs : StrictMono (slabPos (shrink a) 0) := by
    intro i j hij
    rw [coord (a := a) i,coord (a := a) j]
    exact div_lt_div_of_pos_right (h.clear 0 ⟨le_rfl,h.time⟩ hij) (by norm_num)
  have hw (i : Fin (shrink a).m) : slabPos (shrink a) 0 i ∈ Icc (0:ℝ) 1 := by
    rw [coord (a := a) i]
    obtain ⟨hu,hv⟩ := h.window i
    constructor <;> linarith
  rw [← profile]
  exact launch (b := shrink a) H hd h.tails hm h.physical
    (fun i => (h.legal i).2.2.2) (fun i => (h.legal i).1) hs hw

/-- The interaction radius ρ and constant C are inputs. The variation
constant J is common to both budgets, including a zero acoustic budget. -/
theorem prepare (H : Box γ D ε K) (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ η B J : ℝ, 0 < η ∧ 0 < B ∧ 1 ≤ J ∧
    ∀ f : Profile, Near 1 (reference γ) η f →
    2*B*Trains.size γ f ≤ ρ ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ a t, Start γ δ 1 K a t ∧ 8*C*mass a ≤ 1 ∧ 2*mass a ≤ 2*B*Trains.size γ f ∧
        4*acoustic a ≤ J*Trains.amp γ f ∧ (D+1+C)*(2*mass a) ≤ J*Trains.size γ f ∧
        l1 1 (slabProfile γ a 0) f ≤ e m := by
  have hD := H.lip.1
  have hε := H.small
  have hμ : 0 < min ρ ((2*D*ε)/(D+1)) := by positivity
  obtain ⟨η,B,J,hη,hB,hJ,hp⟩ := StartRow12.prepare H hC hμ
  refine ⟨η,B,J,hη,hB,hJ,?_⟩
  intro f hf
  let g := fun x => f (x/4)
  have hg : Near 4 (reference γ) η g := by
    simpa only [mul_one] using scale_near (by norm_num : (0:ℝ) < 4) hf
  have heq : unit g = f := by funext x; simp [unit,g]
  have hsize : full γ g = Trains.size γ f := by rw [full,heq]; rfl
  have hamp : moving γ g = Trains.amp γ f := by rw [moving,heq]; rfl
  obtain ⟨hcap,e,he,hinit⟩ := hp g hg
  rw [hsize] at hcap
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hcap
  refine ⟨h₁,fun i => e i / 4,by simpa using he.div_const (4:ℝ),?_⟩
  intro m δ hd
  obtain ⟨a,t,ha,hsmall,hm,hA,hV,herr⟩ := hinit m (δ/4) (by positivity)
  rw [hsize] at hm hV
  rw [hamp] at hA
  have hu : (D+1)*mass a ≤ D*ε := by
    have hp' := (le_div_iff₀' (by positivity : 0 < D+1)).mp (hm.trans h₂)
    linarith only [hp']
  obtain ⟨c,v,hv,h₃,h₄,h₅⟩ := relaunch H hd ha hu
  refine ⟨c,v,hv,?_⟩
  rw [h₃,h₄,h₅]
  refine ⟨hsmall,hm,hA,hV,?_⟩
  rw [l1_four (h := unit (slabProfile γ a 0)) (fun _ _ => rfl),heq] at herr
  linarith only [herr]

theorem gap (H : Box γ D ε K) (hC : 0 ≤ C) (hb : 0 < b) (hb' : b ≤ 1)
    (hδ : δ ≤ b/64) (ha : Start γ δ 1 K a t) (hv : (D+1+C)*(2*mass a) ≤ b/64) :
    ∀ j, -chi γ b + b/8 ≤ a.s j := by
  have hm : 0 ≤ mass a := Finset.sum_nonneg fun _ _ => (sizes _).1
  have hD := H.lip.1
  have hu : (D+1)*mass a ≤ b/64 := by
    linarith only [hv,mul_nonneg hC hm,mul_nonneg hD.le hm,hm]
  intro j
  exact Run.speed_gap H.gas hb hb' hδ le_rfl (ha.legal j).1 (ha.legal j).2.1.2.1
    (row_small (b := a) H.lip (fun i => (ha.legal i).1) ha.tails.1 hu j)

def steps (b : ℝ) (i : ℕ) := b/64*mesh i

theorem step_bounds (hb : 0 < b) :
    Tendsto (steps b) atTop (𝓝 0) ∧ ∀ i, steps b i ∈ Ioc 0 (b/64) := by
  have ht : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨by unfold steps; simpa only [mul_zero] using ht.const_mul (b/64),?_⟩
  intro i
  have hp : 0 < b/64 := by positivity
  exact ⟨mul_pos hp (Row.portion i).1,mul_le_of_le_one_right hp.le (Row.portion i).2⟩

/-- Uniform mass and separate variation scales for every cutoff order. -/
theorem approx (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ η J R : ℝ, 0 < η ∧ 1 ≤ J ∧ 0 < R ∧
    ∀ {r : ℝ} {f : Profile}, 0 < r → r ≤ η → Near 1 (reference γ) r f →
      Run.Slant.Approx γ 2 J R D r K f := by
  obtain ⟨ρ,C,hρ,hC,solve⟩ := Walk12.Chain.resolve H hk
  obtain ⟨η,B,J,hη,hB,hJ,hprep⟩ := prepare H hC.le hρ
  refine ⟨η,J,4*B,hη,hJ,by positivity,?_⟩
  intro r f hr hr' hf
  have hsize : Trains.size γ f ≤ r := (exact_initial_size hr.le hf).2.1
  have hnn : 0 ≤ Trains.size γ f := ENNReal.toReal_nonneg
  obtain ⟨hcap,e,he,hinit⟩ := hprep f ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal hr')⟩
  refine ⟨2*B*Trains.size γ f,mesh,e,by positivity,?_,fun i => (Row.portion i).1.le,
    tendsto_one_div_add_atTop_nhds_zero_nat,he,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hsize hB.le]
  intro i
  have hd := (Row.portion i).1
  obtain ⟨a,t,ha,hs,hm,hA,hV,herr⟩ := hinit i _ hd
  exact solve i hd ha hs (hm.trans hcap) hm hA hV herr

private theorem neighborhood (hg : 1 < γ) :
    ∃ (K : Set Point) (D ε : ℝ), IsCompact K ∧ Box γ D ε K := by
  let K := Metric.closedBall (base γ) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨D,ε,H⟩ := box hg hk
    (mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) Metric.ball_subset_closedBall)
  exact ⟨K,D,ε,hk,H⟩

/-- The margin on the last passage follows from J*c ≤ 1/64 and the
eventual smallness of the mesh. -/
theorem five (hg : 1 < γ) :
    ∃ J G η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 0 < η ∧
    ∀ {b c r : ℝ} {f : Profile}, 0 < b → b ≤ 1 → 0 < r → G^5*r ≤ c*b → c ≤ η →
    Near 1 (reference γ) r f →
    ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧
      Trains.Restarted γ J c b F U ∧ (∀ k ≤ 5, Near 1 (reference γ) (G^k*r) (F k)) := by
  obtain ⟨K,D,ε,hk,H⟩ := neighborhood hg
  obtain ⟨a,J,R,ha,hJ,hR,hinit⟩ := approx H hk
  have hJ' := zero_lt_one.trans_le hJ
  obtain ⟨G,z,hG,hz,h⟩ := Run.Slant.five hg hk zero_le_two hJ'.le hR H.lip
  refine ⟨J,G,min a (min z ((1/64)/J)),hJ,hG,by positivity,?_⟩
  intro b c r f hb hb' hr hcut hc hf
  have hG' := zero_lt_one.trans_le hG
  have hcb := (show 0 < G^5*r by positivity).trans_le hcut
  have hc' : 0 < c := pos_of_mul_pos_left hcb hb.le
  have hbc := mul_le_of_le_one_right hc'.le hb'
  obtain ⟨h₁,h₂,h₃⟩ : c ≤ a ∧ c ≤ z ∧ c ≤ (1/64)/J := by
    simpa only [le_min_iff] using hc
  refine h hb hb' hr hcut (hbc.trans h₂) ((le_div_iff₀' hJ').mp h₃) hf ?_
  intro k hk' g hnear
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG hk'.le) hr.le
  exact hinit (by positivity) (hu.trans (hcut.trans (hbc.trans h₁))) hnear

open MeasureTheory Trains

/-- The five launches in (6.2)–(6.3), including the final grid bounds,
require no prescribed paths, finite histories, or trace data. The
preceding list of pairs is supplied separately as a Series. -/
theorem forward (hg : 1 < γ) :
    ∃ J G η E : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 0 < η ∧ 0 < E ∧
    ∀ {n j : ℕ} {a : Strengths n} {C D c b r : ℝ}
      {S : ℕ → ℝ → ℝ} {T : Fin j → ℝ → ℝ} {f : Profile},
      0 < n → 0 < b → b ≤ 1 → c ≤ η → E ≤ D → 0 < r → G^5*r ≤ c*b →
      Series γ C c b a j S T →
      (∃ z, S 0 =ᵐ[dx 1] z ∧ eVariationOn z (Ioo 0 1) ≤ ENNReal.ofReal (D*c*j*b^3)) →
      S j = sal γ f → Near 1 (reference γ) r f → ampNN γ f ≤ ENNReal.ofReal (D*b^2) →
      ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧ Restarted γ J c b F U ∧
        let u := midSamples n (incoming γ (F 5))
        let s := midSamples n (sal γ (F 5))
        Forward γ C D c b j a u s ∧
        ∀ i, |(u i).1| ≤ 1/4 ∧ |Real.log (acousticC γ (u i).1 (s i))| ≤ b/8 := by
  obtain ⟨J,G,η,hJ,hG,hη,H⟩ := Unit12.five hg
  obtain ⟨ζ,E,hζ,hE,hp⟩ := Trains.prepare hg hJ
  obtain ⟨ξ,Q,hξ,hQ,hs⟩ := speed_test hg
  refine ⟨J,G,min η (min ζ (min ξ (1/(16*Q)))),E,hJ,hG,by positivity,hE,?_⟩
  intro n j a C D c b r S T f hn hb hb' hc hD hr hcut ht h₀ he hf ha
  have hG₀ := zero_lt_one.trans_le hG
  have hcb := (show 0 < G^5*r by positivity).trans_le hcut
  have hc₀ : 0 < c := pos_of_mul_pos_left hcb hb.le
  have hbc : c*b ≤ c := mul_le_of_le_one_right hc₀.le hb'
  obtain ⟨h₁,h₂,h₃,h₄⟩ : c ≤ η ∧ c ≤ ζ ∧ c ≤ ξ ∧ c ≤ 1/(16*Q) := by
    simpa only [le_min_iff] using hc
  obtain ⟨F,U,hf₀,hrest,_⟩ := H hb hb' hr hcut h₁ hf
  refine ⟨F,U,hf₀,hrest,?_,?_⟩
  · exact hp hD (hbc.trans h₂) ht h₀ (by rw [hf₀]; exact he)
      (by rw [hf₀]; exact ha) hrest.toChain
  intro i
  obtain ⟨hq,hχ⟩ := hs hn hcb (hbc.trans h₃) hrest.final i
  have hq' := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 16*Q)).mp h₄) hb.le
  exact ⟨hq.trans (by linarith only [hq',hb']),hχ.trans (by linarith only [hq'])⟩

end Glass.Unit12

