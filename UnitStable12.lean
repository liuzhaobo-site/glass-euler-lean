import ParamStable12

/-! Horizontal stability of the restarted solutions from an estimate
on finite unit runs. At the modified time six only a one-sided limit
of ordinary horizontal sections is used here. -/
noncomputable section
open Set MeasureTheory Filter Metric Real
open scoped Topology ENNReal
namespace Glass.Green12.Controlled
open New12 New12.Trains Initial12 Evolution12 Evolution12.Run Evolution12.Run.Swept FinishStrip12
variable {γ b A V S δ B M D H J R c G : ℝ} {K : Trains.Box} {k : ℕ}
    {f : Profile} {F : ℕ → Path} {U W : Path}

def RealizedAt (γ b S M δ B : ℝ) (K : Trains.Box) (U : Path) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (C : ℝ) (m : ℕ) (r : Run G ι γ 1 δ C S K m),
      r.total ≤ M ∧ r.Fast b ∧ G.Evolves γ δ M B S K (reference γ) U

theorem RealizedAt.forget (h : RealizedAt γ b S M δ B K U) : Realized γ b S M K U := by
  obtain ⟨G,ι,fi,de,C,m,r,ht,hf,he⟩ := h
  exact ⟨G,ι,fi,de,δ,C,M,B,m,r,ht,hf,he⟩

def UnitRun (γ b S H δ B : ℝ) (K : Trains.Box) (k : ℕ) (U : Path) : Prop :=
  ∃ A V M, 0 ≤ B ∧ M+B ≤ H ∧ History γ b A V S M δ B K (reference γ) k U ∧
    RealizedAt γ b S M δ B K U

def UnitSource (γ b S H : ℝ) (K : Trains.Box) (k : ℕ) (U : Path) : Prop :=
  ∃ (F : ℕ → Path) (δ B : ℕ → ℝ),
    Tendsto δ atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
    (∀ i, UnitRun γ b S H (δ i) (B i) K k (F i)) ∧
    ∀ t ∈ Icc (0:ℝ) 8, Tendsto
      (fun i => l1 1 (slices γ b k (F i) t) (slices γ b k U t)) atTop (𝓝 0)

def UnitEstimate (γ b S H : ℝ) (K : Trains.Box) (k : ℕ) (L : ℝ) : Prop :=
  ∀ {δ B δ' B' : ℝ} {U W : Path}, UnitRun γ b S H δ B K k U →
    UnitRun γ b S H δ' B' K k W →
    ∀ t ∈ Icc (0:ℝ) 8, l1 1 (U t) (W t) ≤
      L*(l1 1 (U 0) (W 0) + (δ+B) + (δ'+B'))

theorem UnitRun.integrable (h : UnitRun γ b S H δ B K k U)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) : Integrable (U t) (dx 1) := by
  obtain ⟨_,_,_,_,_,_,G,ι,fi,de,C,m,r,_,_,he⟩ := h
  obtain ⟨i,hi,ht'⟩ := he.cover t ht
  obtain ⟨hm,heq⟩ := (he.2.2.2.2 i hi).1 t ht'
  rw [heq]
  exact (slab_near hm).1

theorem UnitEstimate.limit {L : ℝ} (h : UnitEstimate γ b S H K k L)
    (hU : UnitSource γ b S H K k U) (hW : UnitSource γ b S H K k W)
    (hu : TimeContinuous 1 8 U) (hw : TimeContinuous 1 8 W)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) :
    l1 1 (U t) (W t) ≤ L*l1 1 (U 0) (W 0) := by
  obtain ⟨F,δ,B,hδ,hB,hF,h₁⟩ := hU
  obtain ⟨P,δ',B',hδ',hB',hP,h₂⟩ := hW
  have lim (r : ℝ) (hr : r ∈ Icc (0:ℝ) 8) (h₆ : r ≠ 6) :
      Tendsto (fun i => l1 1 (F i r) (P i r)) atTop (𝓝 (l1 1 (U r) (W r))) := by
    have he (Y : Path) : slices γ b k Y r = Y r := by funext x; simp [slices,h₆]
    exact l1_tendsto (F := fun i => F i r) (G := fun i => P i r)
      (fun i => (hF i).integrable r hr) (fun i => (hP i).integrable r hr)
      (hu _ hr).1 (hw _ hr).1 (by simpa only [he] using h₁ r hr) (by simpa only [he] using h₂ r hr)
  have H₀ := (((lim 0 (by norm_num) (by norm_num)).add
    (hδ.add hB)).add (hδ'.add hB')).const_mul L
  simp only [add_zero] at H₀
  have H₁ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 8) (h₆ : r ≠ 6) :
      l1 1 (U r) (W r) ≤ L*l1 1 (U 0) (W 0) :=
    le_of_tendsto_of_tendsto' (lim r hr h₆) H₀ (fun i => h (hF i) (hP i) r hr)
  by_cases h₆ : t = 6
  · subst t
    let z := fun i => 6 + mesh i
    have hz (i) : z i ∈ Icc (0:ℝ) 8 := by
      have h' := Initial12.Row.portion i
      unfold z
      constructor <;> linarith [h'.1,h'.2]
    have hl : Tendsto z atTop (𝓝[Icc (0:ℝ) 8] 6) := by
      rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by norm_num) (by norm_num))]
      have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [z] using hd.const_add 6
    have hh := l1_tendsto (F := fun i => U (z i)) (G := fun i => W (z i))
      (fun i => (hu _ (hz i)).1) (fun i => (hw _ (hz i)).1) (hu _ ht).1 (hw _ ht).1
      ((hu _ ht).2.comp hl) ((hw _ ht).2.comp hl)
    exact le_of_tendsto hh (Eventually.of_forall fun i =>
      H₁ _ (hz i) (ne_of_gt (lt_add_of_pos_right _ (Initial12.Row.portion i).1)))
  exact H₁ t ht h₆

def Sourced (solver : FiveSolver γ J G c b) (K : Trains.Box) (S R : ℝ) :=
  ∀ (a : Starts γ G c b) (k : ℕ), k < 5 →
    UnitSource γ b S (R*(G^k*(c*b/G^5))) K k (solver.Y a k)

theorem Sourced.step {solver : FiveSolver γ J G c b}
    (h : Sourced solver K S R)
    (hest : ∀ k < 5, ∃ L : ℝ, 0 < L ∧ UnitEstimate γ b S (R*(G^k*(c*b/G^5))) K k L) :
    solver.StepContinuous := by
  intro k hk a τ hτ
  obtain ⟨L,hL,est⟩ := hest k hk
  refine ⟨τ/L,by positivity,?_⟩
  intro d hd t ht
  have hr (x : Starts γ G c b) := (solver.ends x).2.1
  have hl := est.limit (h a k hk) (h d k hk) ((hr a).budget k hk).1 ((hr d).budget k hk).1
    t (Ioo_subset_Icc_self ht)
  rw [(hr a).start k hk,(hr d).start k hk] at hl
  exact hl.trans ((le_div_iff₀' hL).mp hd)

end Glass.Green12.Controlled
