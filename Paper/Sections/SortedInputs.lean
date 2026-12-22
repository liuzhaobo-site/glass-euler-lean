import Paper.Sections.SortedMotion
import Paper.Sections.SortCohesion
import Paper.Sections.SortedFamily

/-! §§8.4–9.3. Abstract the remaining construction at finite resolution.
The raw evolution does not take the hitting times, future costs, glued map
or any estimates at its fixed points as inputs. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Classical Topology
namespace Glass.LeafTable

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ] {H₀ φ : ℝ → ℝ}

def Evolves (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n N : ℕ)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) : Prop :=
  ∃ (κ : Type) (_i : Fintype κ) (e : DyadicLabel N n ↪ κ)
    (T : LaunchTable H N (DyadicLabel.principals e)) (F : SortedFamily H c b N n κ),
    (∀ σ x, Laws γ H₀ φ e T hw σ (F σ x) x) ∧
    (∀ σ, Varies σ e (F σ)) ∧
    ∀ σ ρ x (h : x ∈ chamber σ) (k : x ∈ chamber ρ),
      SameMotion e σ ρ (F σ ⟨x,h⟩) (F ρ ⟨x,k⟩)

theorem resolution (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
      ∀ᶠ N : ℕ in atTop, ∃ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        Evolves γ H c b H₀ φ n N hw → AtResolution γ H c b H₀ φ n N := by
  have h₀ : 0 ≤ H := by linarith
  obtain ⟨α,hα,hclock⟩ := clock_on_branch hg hH hc hφ
  obtain ⟨β,hβ,hagree⟩ := agrees_of_data hg h₀
  obtain ⟨δ,hδ,hgrid⟩ := finish_grid (H₀ := H₀) hg h₀ hφ
  refine ⟨min α (min β δ),by positivity,?_⟩
  intro b hb c h n
  obtain ⟨ha,h'⟩ := le_min_iff.mp hb.2
  obtain ⟨hb',hd⟩ := le_min_iff.mp h'
  have hlim : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hs : Tendsto (fun N : ℕ => H * √(meshWidth 0 N)) atTop (𝓝 0) := by
    simpa using hlim.sqrt.const_mul H
  filter_upwards [eventually_ge_atTop (2^n),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N hN hw hsmall
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hw' : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16) := ⟨mesh_width_pos _ hn,hw.le⟩
  refine ⟨hw',?_⟩
  rintro ⟨κ,i,e,T,F,hf,hv,hsame⟩
  have ht (σ) := hclock b ⟨hb.1,ha⟩ c h (F := F σ) hn
    (fun x => (hf σ x).raw) (hv σ)
  choose τ htime hreg using ht
  let G : SortedFamily H c b N n κ := fun σ x => finish H₀ φ e σ (F σ x) x (τ σ x)
  have hvalid (σ) (x) : (G σ x).Valid γ (reference γ) c b :=
    finish_valid hn hw'.2 hφ (hf σ x).raw (htime σ x)
  refine ⟨κ,i,G,hreg,hvalid,?_,?_,fun σ => (hv σ).path,?_⟩
  · intro σ x
    exact sorted_seed σ x.val.2.val (G σ x) (hf σ x).raw.pos (hf σ x).raw.left
  · apply hagree b ⟨hb.1,hb'⟩ c h (e := e) G hvalid
      (fun σ x => finish_timing (htime σ x))
    intro σ ρ x u v
    exact same_data hc h₀ hw' hsmall.le (hf σ ⟨x,u⟩).raw
      (hf ρ ⟨x,v⟩).raw (hsame σ ρ x u v)
  · intro σ x _
    exact hgrid b ⟨hb.1,hd⟩ c h hN (hf σ x) (htime σ x)

def MotionConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ IsLeafKernel φ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        Evolves γ H c b H₀ φ n N hw

theorem sorted_of_motion (hm : MotionConstruction) : SortedConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := hm γ hg
  obtain ⟨ε,hε,hs⟩ := resolution hg hH hc hφ
  refine ⟨H,min c₀ 1,H₀,φ,hH,lt_min hc₀ one_pos,hc,hφ,?_⟩
  intro c h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h.2
  obtain ⟨b₀,hb₀,hb⟩ := hr c ⟨h.1,h₁⟩
  refine ⟨min b₀ ε,lt_min hb₀ hε,?_⟩
  intro b h' n
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h'.2
  filter_upwards [hb b ⟨h'.1,h₃⟩ n,hs b ⟨h'.1,h₄⟩ c ⟨h.1,h₂⟩ n] with N he hex
  obtain ⟨hw,hres⟩ := hex
  exact hres (he hw)

theorem reverse_of_motion (hm : MotionConstruction) : ReverseTarget :=
  reverse_of_sorted (sorted_of_motion hm)

end Glass.LeafTable
