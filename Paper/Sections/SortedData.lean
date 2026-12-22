import Paper.Sections.SortedStep
import Paper.Sections.SortPath
import Paper.Sections.GridRuns

/-! §§6,8.4,9.2. The auxiliary space uses unsorted slot coordinates.
Only the continuous updates and the reconstructed paths are glued.
All endpoint estimates take place in a sorted branch. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass.LeafTable

variable {H c b γ : ℝ} {N n : ℕ} {κ : Type} [Fintype κ] {H₀ φ : ℝ → ℝ}

def BranchFixed (F : SortedFamily H c b N n κ) (σ : Order H N n) (x : Branch c b σ) :=
  (F σ x).update (preSlots (slots H N n) σ) c b = sortedSlot σ x.val.2.val

structure Branches (γ : ℝ) (H₀ φ : ℝ → ℝ) (F : SortedFamily H c b N n κ) : Prop where
  reg : ∀ σ, TrialRun.Regular (F σ) (preSlots (slots H N n) σ)
  valid : ∀ σ x, (F σ x).Valid γ (reference γ) c b
  seed : ∀ σ x, (F σ x).Seeded (preSlots (slots H N n) σ)
    (sortedSlot σ x.val.2.val) (sortedTag σ)
  agree : Agrees F
  path : ∀ σ, ContinuousOn (fun z : Branch c b σ × ℝ × ℝ => (F σ z.1).U z.2.1 z.2.2)
    (univ ×ˢ Icc 0 H ×ˢ Icc 0 1)
  grid : ∀ σ x, BranchFixed F σ x →
    GridMotion γ H₀ φ (preSlots (slots H N n) σ) (sortedTag σ) x.val.1 (F σ x)

theorem branch_data (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε c₁ C : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < C ∧
      ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
      ∀ {κ : Type} [Fintype κ] {N n : ℕ} {F : SortedFamily H c b N n κ},
      0 < N → Branches γ H₀ φ F →
      ∃ d : ReverseData N c b, ReverseConditions γ C H d ∧
        ∀ U, FixedTrial d U ↔ ∃ σ x, BranchFixed F σ x ∧ U = (F σ x).U := by
  have hp : reference γ 1 = 0 := rfl
  obtain ⟨α,hα,hu⟩ := glue_update hg (show 2 ≤ H by linarith)
  obtain ⟨β,c₁,hβ,hc₁,hle,hs⟩ := first_prescribed hg hp hH
  obtain ⟨δ,C,hδ,hC,he⟩ := run_endpoint hg hH
  refine ⟨min α (min β δ),c₁,C,by positivity,hc₁,hC,?_⟩
  intro b hb c h κ _ N n F hN hf
  obtain ⟨ha,hh⟩ := le_min_iff.mp hb.2
  obtain ⟨hb',hd⟩ := le_min_iff.mp hh
  have hsmall : c ∈ Ioc (0:ℝ) 1 := ⟨h.1,h.2.trans hle⟩
  obtain ⟨f,hf',hrep⟩ := hu b ⟨hb.1,ha⟩ c hsmall F hf.reg hf.valid hf.agree
  obtain ⟨V,hV,hpath⟩ := glue_path (fun σ x => (F σ x).U) hf.path
    (fun σ ρ x h k => (hf.agree σ ρ x h k).2)
  have eq (σ) (x : Branch c b σ) : f x.val = x.val.2 ↔ BranchFixed F σ x := by
    rw [Subtype.ext_iff,hrep σ x.val x.property]
    exact step_fixed σ _ _
  obtain ⟨hK,hconv,hne⟩ := slot_spec (slots H N n) (n+1) (Fin (10*N))
    (show 0 ≤ H by linarith) hb.1 c
  have endpts (W z) (hz : f (W,z) = z) :
      SliceEq 1 (V (W,z) 0) (const (reference γ)) ∧
      Budget 1 H (reference γ) (C*b) (V (W,z)) ∧
      EntropyBudget γ 1 H (reference γ) (C*b^3) (V (W,z)) ∧
      ReverseEndpoint γ C b W (V (W,z) H) := by
    let a : Domain H c b N n := (W,z)
    let σ := Tuple.sort a.2.val.1.1
    let x : Branch c b σ := ⟨a,chamber_mem_sort a⟩
    have hx := (eq σ x).mp hz
    obtain ⟨r,i,y,O,S,w,hm,hr,_⟩ := hf.grid σ x hx
    have hpass := (hr.allPass hc hN hm).first
    have hterm := hs b ⟨hb.1,hb'⟩ c h hN (hf.valid σ x) hpass (hf.seed σ x) hx
    have ht := hV.1 a
    rw [hpath σ a x.property] at ht
    rw [hpath σ (W,z) x.property]
    exact he b ⟨hb.1,hd⟩ c hsmall (hf.valid σ x) hpass.assigned
      (hf.seed σ x).initial hx ht hterm
  obtain ⟨d,hcond,hfixed⟩ := euclidean_trial f V hne hK hconv hf' hV endpts
  refine ⟨d,hcond,fun U => (hfixed U).trans ?_⟩
  constructor
  · rintro ⟨W,z,hz,rfl⟩
    exact ⟨_,⟨(W,z),chamber_mem_sort (W,z)⟩,(eq _ _).mp hz,hpath _ _ (chamber_mem_sort _)⟩
  rintro ⟨σ,x,hx,rfl⟩
  exact ⟨x.val.1,x.val.2,(eq σ x).mpr hx,(hpath σ x.val x.property).symm⟩

end Glass.LeafTable

