import Next.SourceModel
import Next.ResolutionCount

/-! §§6,8–9. Pass from the source estimates to the sorted fixed
point inputs at all sufficiently fine meshes (threshold depending on n). -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Classical Topology
namespace Glass.LeafTable
variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ}

theorem source_resolution (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
      ∀ᶠ N : ℕ in atTop, ∃ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        SourceModel γ H c b H₀ hφ n N hw → AtResolution γ H c b H₀ φ n N := by
  have h₀ : 0 ≤ H := by linarith
  obtain ⟨α,hα,hclock⟩ := clock_on_branch hg hH hc hφ
  obtain ⟨β,hβ,hagree⟩ := agrees_of_data hg h₀
  obtain ⟨δ,hδ,hgrid⟩ := finish_grid (H₀ := H₀) hg h₀ hφ
  refine ⟨min 1 (min α (min β δ)),by positivity,?_⟩
  intro b hb c h n
  obtain ⟨hb₁,hbε⟩ := le_min_iff.mp hb.2
  obtain ⟨ha,h'⟩ := le_min_iff.mp hbε
  obtain ⟨hb',hd⟩ := le_min_iff.mp h'
  have hlim : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hs : Tendsto (fun N : ℕ => H * √(meshWidth 0 N)) atTop (𝓝 0) := by
    simpa using hlim.sqrt.const_mul H
  filter_upwards [TrialLabels.eventually_fine H n,eventually_count h₀ n,
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N hN₀ hf hsmall
  obtain ⟨hN,hw',hr⟩ := hN₀
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨hw',?_⟩
  intro model
  let κ := TrialLabels H N n
  let e := TrialLabels.embed H N n
  obtain ⟨F,hf,hv,hsame⟩ := (model.total hg hH hc ⟨hb.1.le,hb₁⟩ h.2 hf).realize hg h₀ hb.1 hc hr hsmall.le
  have ht (σ) := hclock b ⟨hb.1,ha⟩ c h (F := F σ) hn
    (fun x => (hf σ x).raw) (hv σ)
  choose τ htime hreg using ht
  let G : SortedFamily H c b N n κ := fun σ x => finish H₀ φ e σ (F σ x) x (τ σ x)
  have hvalid (σ) (x) : (G σ x).Valid γ (reference γ) c b :=
    finish_valid hn hw'.2 hφ (hf σ x).raw (htime σ x)
  refine ⟨κ,inferInstance,G,hreg,hvalid,?_,?_,fun σ => (hv σ).path,?_⟩
  · intro σ x
    exact sorted_seed σ x.val.2.val (G σ x) (hf σ x).raw.pos (hf σ x).raw.left
  · apply hagree b ⟨hb.1,hb'⟩ c h (e := e) G hvalid
      (fun σ x => finish_timing (htime σ x))
    intro σ ρ x u v
    exact hsame σ ρ x u v (τ σ ⟨x,u⟩) (τ ρ ⟨x,v⟩)
  · intro σ x _
    exact hgrid b ⟨hb.1,hd⟩ c h hN (hf σ x) (htime σ x)

def SourceConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ ∃ hφ : IsLeafKernel φ,
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16),
        SourceModel γ H c b H₀ hφ n N hw

theorem sorted_of_sources (hm : SourceConstruction) : SortedConstruction := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := hm γ hg
  obtain ⟨ε,hε,hs⟩ := source_resolution hg hH hc hφ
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

theorem reverse_of_sources (hm : SourceConstruction) : ReverseTarget :=
  reverse_of_sorted (sorted_of_sources hm)

end Glass.LeafTable
