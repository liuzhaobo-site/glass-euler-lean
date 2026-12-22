import GraphCont12
import SamplesCont12

/-! A horizontal selection criterion for the five transfers. The solver
including a single swept bound is chosen before asking about stability.
The terminal graph itself is never assumed continuous. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped ENNReal Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12 Controlled
variable {A : Type*} [TopologicalSpace A] {γ Z J G c b : ℝ} {n : ℕ}

theorem terminal_of_horizontal (hg : 1 < γ) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n)
    (hs : closedBall (reference γ) (c*b) ⊆ {u | Physical γ u})
    (h : ∀ (g : A → Profile) (P : A → ℕ → Profile) (Y : A → ℕ → Path),
      ContinuousL1 g → (∀ a, FiveEnds γ J G c b (g a) (P a) (Y a)) →
      Horizontal (fun a => Y a 4) ∧ ∃ D, ∀ a, RetainedWith γ b D (Y a 4) (P a 5)) :
    TerminalContinuous A γ J G c b n := by
  intro g P Y hcont hw
  obtain ⟨hl,D,hr⟩ := h g P Y hcont hw
  have hY (a : A) := (hw a).2.1
  have he := graph_continuous hg hb (fun a => (hY a).time 4 (by decide))
    (fun a => (hY a).final.1) hr hl
  exact samples_continuous hg hn (mul_pos hc hb).le hs (fun a => (hY a).final) he

abbrev Starts (γ G c b : ℝ) :=
  {g : Profile // Near 1 (reference γ) (c*b/G^5) g}

structure FiveSolver (γ J G c b : ℝ) where
  P : Starts γ G c b → ℕ → Profile
  Y : Starts γ G c b → ℕ → Path
  D : ℝ
  ends : ∀ g, FiveEnds γ J G c b g.val (P g) (Y g)
  retained : ∀ g, RetainedWith γ b D (Y g 4) (P g 5)

/-- Only the fifth *horizontal* solution is used. -/
def FiveSolver.Stable (s : FiveSolver γ J G c b) (A : Type*) [TopologicalSpace A] :=
  ∀ g : A → Starts γ G c b, ContinuousL1 (fun a => (g a).val) →
    Horizontal (fun a => s.Y (g a) 4)


/-- A one-step criterion may be local in the incoming datum. Only
the horizontal solution operator for the chosen runs is involved. -/
def FiveSolver.StepContinuous (s : FiveSolver γ J G c b) :=
  ∀ k < 5, ∀ f, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ g, l1 1 (s.P f k) (s.P g k) ≤ δ →
      ∀ t ∈ Ioo (0:ℝ) 8, l1 1 (s.Y f k t) (s.Y g k t) ≤ ε

theorem FiveSolver.StepContinuous.stable {s : FiveSolver γ J G c b}
    (h : s.StepContinuous) : s.Stable A := by
  intro g hcont
  have hx (k : ℕ) (hk : k < 5) (hc : ContinuousL1 (fun a => s.P (g a) k)) :
      Horizontal (fun a => s.Y (g a) k) := by
    intro a ε hε
    obtain ⟨δ,hδ,H⟩ := h k hk (g a) ε hε
    filter_upwards [hc a δ hδ] with z hz using H (g z) hz
  have hp (k : ℕ) (hk : k ≤ 4) : ContinuousL1 (fun a => s.P (g a) k) := by
    induction k with
    | zero =>
      have he : (fun a => s.P (g a) 0) = (fun a => (g a).val) := funext fun a => (s.ends (g a)).1
      rw [he]
      exact hcont
    | succ k ih =>
      have he (f : Starts γ G c b) : s.P f (k+1) = s.Y f k 6 := by
        rw [(s.ends f).2.1.end_eq k (by omega)]
        funext x
        simp [slices,show k ≠ 4 by omega]
      intro a ε hε
      filter_upwards [hx k (by omega) (ih (by omega)) a ε hε] with z hz
      rw [he,he]
      exact hz 6 (by norm_num)
  exact hx 4 (by decide) (hp 4 le_rfl)

theorem FiveSolver.terminal (s : FiveSolver γ J G c b)
    (hg : 1 < γ) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n)
    (hs : closedBall (reference γ) (c*b) ⊆ {u | Physical γ u})
    (ht : s.Stable A) : TerminalFamily A γ J G c b n := by
  intro g hcont hw
  let f (a : A) : Starts γ G c b := ⟨g a,hw a⟩
  have hY (a : A) := (s.ends (f a)).2.1
  have he := graph_continuous hg hb (fun a => (hY a).time 4 (by decide))
    (fun a => (hY a).final.1) (fun a => s.retained (f a)) (ht f hcont)
  obtain ⟨h₁,h₂⟩ := samples_continuous hg hn (mul_pos hc hb).le hs (fun a => (hY a).final) he
  exact ⟨fun a => s.P (f a),fun a => s.Y (f a),h₁,h₂,fun a => s.ends (f a)⟩

theorem horizontal_family (hg : 1 < γ) :
    ∃ J G η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 0 < η ∧
    ∀ {b c : ℝ}, 0 < b → b ≤ 1 → 0 < c → c ≤ η →
      ∃ s : FiveSolver γ J G c b, ∀ {A : Type*} [TopologicalSpace A] {n : ℕ},
        0 < n → s.Stable A → TerminalFamily A γ J G c b n := by
  obtain ⟨J,G,η,hJ,hG,hη,h⟩ := traced_five_uniform hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,hρ,hphys⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  refine ⟨J,G,min η ρ,hJ,hG,lt_min hη hρ,?_⟩
  intro b c hb hb' hc hc'
  have hG' := zero_lt_one.trans_le hG
  have hcut : G^5*(c*b/G^5) ≤ c*b := by rw [mul_div_cancel₀ _ (by positivity : G^5 ≠ 0)]
  obtain ⟨D,hd⟩ := h hb hb' (by positivity) hcut (hc'.trans (min_le_left _ _))
  choose P Y h₀ hY hf hr using fun g : Starts γ G c b => hd g.property
  let s : FiveSolver γ J G c b := ⟨P,Y,D,fun g => ⟨h₀ g,hY g,hf g,fun ha hl => ⟨D,hr g ha hl⟩⟩,hr⟩
  have hs : closedBall (reference γ) (c*b) ⊆ {u | Physical γ u} :=
    (closedBall_subset_closedBall ((mul_le_of_le_one_right hc.le hb').trans
      (hc'.trans (min_le_right _ _)))).trans hphys
  exact ⟨s,fun hn => s.terminal hg hb hc hn hs⟩

theorem horizontal_stitch (hg : 1 < γ) (hZ : 0 < Z) :
    ∃ J G K s η E H : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < s ∧ s ≤ 1 ∧
      0 < η ∧ 0 < E ∧ 0 < H ∧
    ∀ {b c : ℝ}, 0 < c → c ≤ η → 0 < b → b ≤ s*c →
    ∃ solver : FiveSolver γ J G c b,
    ∀ {A : Type*} [TopologicalSpace A] {n j : ℕ} {C : ℝ} {f : Profile}
      (u : A → Strengths n) (x : A → ↥(blocks n j)),
      0 < n → 0 < j → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → Continuous u → Continuous x →
      (∀ a, ‖u a‖ ≤ √c*b) → ParamLaunch A γ Z C c b n →
      solver.Stable A →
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
  obtain ⟨J,G,α,hJ,hG,hα,hfive⟩ := horizontal_family hg
  obtain ⟨s,K,hs,hs',hK,hgo⟩ := param_trains hg hG hZ
  obtain ⟨ζ,E,hζ,hE,hprep⟩ := Trains.prepare hg hJ
  obtain ⟨δ,D,hδ,hD,hst⟩ := complete hg hJ
  have hK' := zero_lt_one.trans_le hK
  let η := min 1 (min α (min ζ δ))
  refine ⟨J,G,K,s,η,max E (max K Z),K+2*Z+5*D,hJ,hG,hK,hs,hs',by unfold η; positivity,
    hE.trans_le (le_max_left _ _),by positivity,?_⟩
  intro b c hc hc' hb hb'
  obtain ⟨h₀,h₁,h₂,h₃⟩ : c ≤ 1 ∧ c ≤ α ∧ c ≤ ζ ∧ c ≤ δ := by
    simpa only [η,le_min_iff] using hc'
  have hb₀ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans h₀)
  have hbc := mul_le_of_le_one_right hc.le hb₀
  obtain ⟨solver,hsol⟩ := hfive hb hb₀ hc h₁
  refine ⟨solver,?_⟩
  intro A inst n j C f u x hn hj hj' hf hu hx ha launch ht
  obtain ⟨y,g,hy,hg',hrun⟩ := hgo u x hj hc h₀ hb hb' hj' hf hu hx ha launch
  have hnear (a : A) : Near 1 (reference γ) (c*b/G^5) (g a) := by
    obtain ⟨L,R,F,M,X,T,_,hF,_,_,_,_,h,_⟩ := hrun a
    rw [← hF]
    exact (h.full j le_rfl).norm
  obtain ⟨P,Y,hpairs,hent,hen⟩ := hsol hn ht g hg' hnear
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

