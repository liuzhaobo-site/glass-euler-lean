import ParamPlay12
import TracedStitch12

/-! A trial on a joint space of strengths, offsets and auxiliary
parameters. Continuity of the two terminal sample vectors is kept
separate from continuity of the six-unit solutions. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12
variable {A : Type*} [TopologicalSpace A] {γ Z J G c b : ℝ} {n : ℕ}

def FiveEnds (γ J G c b : ℝ) (g : Profile) (P : ℕ → Profile) (Y : ℕ → Path) :=
  P 0 = g ∧ Restarted γ J c b P Y ∧
  (∀ k ≤ 5, Near 1 (reference γ) (G^k*(c*b/G^5)) (P k)) ∧ Retained γ b (Y 4) (P 5)

def TerminalContinuous (A : Type*) [TopologicalSpace A] (γ J G c b : ℝ) (n : ℕ) : Prop :=
  ∀ (g : A → Profile) (P : A → ℕ → Profile) (Y : A → ℕ → Path),
    ContinuousL1 g → (∀ a, FiveEnds γ J G c b (g a) (P a) (Y a)) →
      Continuous (fun a => pairs n γ (P a 5)) ∧
      Continuous (fun a => IncidentStrip12.ent n γ (P a 5))

def TerminalFamily (A : Type*) [TopologicalSpace A] (γ J G c b : ℝ) (n : ℕ) : Prop :=
  ∀ g : A → Profile, ContinuousL1 g → (∀ a, Near 1 (reference γ) (c*b/G^5) (g a)) →
    ∃ (P : A → ℕ → Profile) (Y : A → ℕ → Path),
      Continuous (fun a => pairs n γ (P a 5)) ∧
      Continuous (fun a => IncidentStrip12.ent n γ (P a 5)) ∧
      ∀ a, FiveEnds γ J G c b (g a) (P a) (Y a)

theorem traced_family (hg : 1 < γ) :
    ∃ J G η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 0 < η ∧
    ∀ {A : Type*} [TopologicalSpace A] {n : ℕ} {b c : ℝ},
      0 < b → b ≤ 1 → 0 < c → c ≤ η →
      TerminalContinuous A γ J G c b n → TerminalFamily A γ J G c b n := by
  obtain ⟨J,G,η,hJ,hG,hη,h⟩ := traced_five hg
  refine ⟨J,G,η,hJ,hG,hη,?_⟩
  intro A inst n b c hb hb' hc hc' hs g hcont hnear
  have hG' := zero_lt_one.trans_le hG
  have hcut : G^5*(c*b/G^5) ≤ c*b := by rw [mul_div_cancel₀ _ (by positivity : G^5 ≠ 0)]
  choose P Y h₀ hY hp hr using fun a => h hb hb' (by positivity) hcut hc' (hnear a)
  have hl (a : A) : FiveEnds γ J G c b (g a) (P a) (Y a) := ⟨h₀ a,hY a,hp a,hr a⟩
  exact ⟨P,Y,(hs g P Y hcont hl).1,(hs g P Y hcont hl).2,hl⟩

theorem param_stitch (hg : 1 < γ) (hZ : 0 < Z) :
    ∃ J G K s η E H : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < s ∧ s ≤ 1 ∧
      0 < η ∧ 0 < E ∧ 0 < H ∧
    ∀ {A : Type*} [TopologicalSpace A] {n j : ℕ} {C b c : ℝ} {f : Profile}
      (u : A → Strengths n) (x : A → ↥(blocks n j)),
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → Continuous u → Continuous x →
      (∀ a, ‖u a‖ ≤ √c*b) → ParamLaunch A γ Z C c b n →
      TerminalContinuous A γ J G c b n →
      ∃ (y : A → ↥(blocks n j)) (W : A → Profile),
        Continuous y ∧ Continuous (fun a => pairs n γ (W a)) ∧
        Continuous (fun a => IncidentStrip12.ent n γ (W a)) ∧
        ∀ a, ∃ U : Path,
          SliceEq 1 (U 0) f ∧ Admissible γ 1 (lastStart j+8) U ∧
          Budget 1 (lastStart j+8) (reference γ) ((Z+1)*b) U ∧
          EntropyBudget γ 1 (lastStart j+8) (reference γ) (H*j*b^3) U ∧
          Near 1 (reference γ) (c*b) (W a) ∧ Ent γ (H*j*b^3) (W a) ∧
          Captured γ b (lastStart j) U (W a) ∧
          (y a = x a → ∀ {D : ℝ}, E ≤ D →
            Forward γ C D c b j (u a) (pairs n γ (W a)) (IncidentStrip12.ent n γ (W a))) := by
  obtain ⟨J,G,α,hJ,hG,hα,hfive⟩ := traced_family hg
  obtain ⟨s,K,hs,hs',hK,hgo⟩ := param_trains hg hG hZ
  obtain ⟨ζ,E,hζ,hE,hprep⟩ := Trains.prepare hg hJ
  obtain ⟨δ,D,hδ,hD,hst⟩ := complete hg hJ
  have hK' := zero_lt_one.trans_le hK
  let η := min 1 (min α (min ζ δ))
  refine ⟨J,G,K,s,η,max E (max K Z),K+2*Z+5*D,hJ,hG,hK,hs,hs',by unfold η; positivity,
    hE.trans_le (le_max_left _ _),by positivity,?_⟩
  intro A inst n j C b c f u x _ hj hc hc' hb hb' hj' hf hu hx ha launch ht
  obtain ⟨h₀,h₁,h₂,h₃⟩ : c ≤ 1 ∧ c ≤ α ∧ c ≤ ζ ∧ c ≤ δ := by
    simpa only [η,le_min_iff] using hc'
  have hb₀ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans h₀)
  have hbc := mul_le_of_le_one_right hc.le hb₀
  obtain ⟨y,g,hy,hg',hrun⟩ := hgo u x hj hc h₀ hb hb' hj' hf hu hx ha launch
  have hnear (a : A) : Near 1 (reference γ) (c*b/G^5) (g a) := by
    obtain ⟨L,R,F,M,X,T,_,hF,_,_,_,_,h,_⟩ := hrun a
    rw [← hF]
    exact (h.full j le_rfl).norm
  obtain ⟨P,Y,hpairs,hent,hen⟩ := hfive hb hb₀ hc h₁ ht g hg' hnear
  refine ⟨y,fun a => P a 5,hy,hpairs,hent,?_⟩
  intro a
  obtain ⟨L,R,F,M,X,T,hi,hF,hl,hr,_,_,h,hrec⟩ := hrun a
  obtain ⟨hp,hY,_,htr⟩ := hen a
  have hp' := hp.trans hF.symm
  obtain ⟨U,hsu,he,he'⟩ := hst hj hK' hZ hc h₀ hb (hbc.trans h₃) h hp' hY
  rw [hi] at hsu
  have hle : max (Z*b) (c*b) ≤ (Z+1)*b :=
    max_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le)
      (mul_le_mul_of_nonneg_right (h₀.trans (le_add_of_nonneg_left hZ.le)) hb.le)
  refine ⟨U,hsu.piece.start,hsu.piece.admissible,(hsu.piece.widen hle).budget,
    he,hY.final,he',htr hsu.last hsu.piece.time,?_⟩
  intro hfix D' hd
  obtain ⟨he₀,hk,hz⟩ : E ≤ D' ∧ K ≤ D' ∧ Z ≤ D' := by simpa only [max_le_iff] using hd
  exact hprep he₀ (hbc.trans h₂) (h.recorded hl hr (hrec hfix)) (h.first hk hc hb)
    (by rw [hp']) (by rw [hp']; exact (h.last hz hj).2) hY.toChain

end Glass.Green12

