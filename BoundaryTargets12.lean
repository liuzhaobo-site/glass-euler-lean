import BoundaryControls12
import BoundaryFrame12
import Paper.Main

/-! Endpoint limits and explicit boundary controls on the very same
trajectories as the local and global control statements. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Boundary12
variable {γ L T ρ : ℝ} {p q : State} {U : Path} {f g : Profile}

def StrongEnds (L T : ℝ) (U : Path) (f g : Profile) : Prop :=
  Tendsto (fun t => l1 L (U t) f) (𝓝[Icc 0 T] 0) (𝓝 0) ∧
  Tendsto (fun t => l1 L (U t) g) (𝓝[Icc 0 T] T) (𝓝 0)

theorem ends (hT : 0 < T) (hc : TimeContinuous L T U)
    (hi : SliceEq L (U 0) f) (hf : SliceEq L (U T) g) : StrongEnds L T U f g :=
  ⟨strong_trace hc (left_mem_Icc.mpr hT.le) hi,
    strong_trace hc (right_mem_Icc.mpr hT.le) hf⟩

def WithControls (L T : ℝ) (P : State → Prop) (U : Path) : Prop :=
  ∃ K : Set State, IsCompact K ∧ K ⊆ {u | P u} ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) ∧ Controls L T K U

theorem budget_controls (hL : 0 < L) (hT : 0 < T) (hu : Admissible γ L T U)
    (hb : Budget L T p ρ U) (hi : SliceEq L (U 0) f) (hf : SliceEq L (U T) g) :
    StrongEnds L T U f g ∧ WithControls L T (Physical γ) U := by
  obtain ⟨K,hk,hp,hv⟩ := hu.2.1
  have ht (t : ℝ) (ht : t ∈ Icc 0 T) : tv L (U t) < ∞ :=
    lt_of_le_of_lt ((le_add_left le_rfl).trans (hb.2 t ht).2) ENNReal.ofReal_lt_top
  exact ⟨ends hT hb.1 hi hf,K,hk,hp,hv,controls hL hb.1 ht hk.isClosed hv⟩

theorem reach_iff_controls (hL : 0 < L) :
    Reach γ L T p ρ f q ↔ 0 < T ∧ Physical γ q ∧
      ∃ U : Path, Admissible γ L T U ∧ Budget L T p ρ U ∧
        SliceEq L (U 0) f ∧ SliceEq L (U T) (const q) ∧
        StrongEnds L T U f (const q) ∧ WithControls L T (Physical γ) U := by
  constructor
  · rintro ⟨hT,hq,U,hu,hb,hi,hf⟩
    exact ⟨hT,hq,U,hu,hb,hi,hf,budget_controls hL hT hu hb hi hf⟩
  · rintro ⟨hT,hq,U,hu,hb,hi,hf,_⟩
    exact ⟨hT,hq,U,hu,hb,hi,hf⟩

theorem Interior.map {a : ℝ} {u : State} (h : Interior L a f u)
    {F : State → State} (hc : Continuous F) : Interior L a (F ∘ f) (F u) := by
  intro ε he
  obtain ⟨δ,hd,hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u)) ε he
  obtain ⟨r,hr,hf⟩ := h _ (half_pos hd)
  refine ⟨r,hr,?_⟩
  filter_upwards [hf] with x hx
  intro hw
  rw [← dist_eq_norm]
  exact (hb (by rw [dist_eq_norm]; exact (hx hw).trans_lt (half_lt_self hd))).le

theorem WithControls.map {P Q : State → Prop} (h : WithControls L T P U)
    {F : State → State} (hc : Continuous F) (hp : ∀ u, P u → Q (F u)) :
    WithControls L T Q (fun t x => F (U t x)) := by
  obtain ⟨K,hk,hs,hv,b₀,b₁,h₀,h₁,hb⟩ := h
  refine ⟨F '' K,hk.image hc,?_,?_,F ∘ b₀,F ∘ b₁,hc.measurable.comp h₀,hc.measurable.comp h₁,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact hp u (hs hu)
  · intro t ht
    filter_upwards [hv t ht] with x hx using mem_image_of_mem F hx
  · intro t
    obtain ⟨hl,hr,hl',hr'⟩ := hb t
    exact ⟨mem_image_of_mem F hl,mem_image_of_mem F hr,hl'.map hc,hr'.map hc⟩

def ExplicitGlobal : Prop :=
  ∀ γ L : ℝ, 1 < γ → 0 < L → ∀ a b : State, PhysicalW a → PhysicalW b →
  entropyW γ a < entropyW γ b → ∀ η : ℝ, 0 < η →
  ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧ ∀ f : Profile, Near L a ε f →
  ∃ w : Path, Admissible γ L T (fun t x => conserved γ (w t x)) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, PhysicalW (w t x)) ∧
    TimeLip L T w ∧ SliceEq L (w 0) f ∧ SliceEq L (w T) (const b) ∧
    (∀ t ∈ Icc 0 T, tv L (w t) ≤ ENNReal.ofReal η) ∧
    StrongEnds L T w f (const b) ∧ WithControls L T PhysicalW w ∧
    TimeLip L T (fun t x => conserved γ (w t x)) ∧
    StrongEnds L T (fun t x => conserved γ (w t x)) (conserved γ ∘ f) (const (conserved γ b)) ∧
    WithControls L T (Physical γ) (fun t x => conserved γ (w t x))

theorem global_iff_controls : GlobalTarget ↔ ExplicitGlobal := by
  constructor
  · intro h γ L hg hL a b ha hb hS η hη
    obtain ⟨ε,T,he,hT,hsol⟩ := h γ L hg hL a b ha hb hS η hη
    refine ⟨ε,T,he,hT,?_⟩
    intro f hf
    obtain ⟨w,hu,hw,ht,hi,hf',hv⟩ := hsol f hf
    obtain ⟨⟨K,hK,hp,hval⟩,hU⟩ := physical_frame hg hu hw ht
    have cont {V : Path} (h : TimeLip L T V) : TimeContinuous L T V := by
      obtain ⟨D,_,hD⟩ := h.2
      exact lip_continuous h.1 (C := D) hD
    have hctl : WithControls L T PhysicalW w :=
      ⟨K,hK,hp,hval,controls hL (cont ht) (fun t h => (hv t h).trans_lt ENNReal.ofReal_lt_top)
        hK.isClosed hval⟩
    refine ⟨w,hu,hw,ht,hi,hf',hv,ends hT (cont ht) hi hf',hctl,hU,
      ends hT (cont hU) ?_ ?_,hctl.map (conserved_smooth γ).continuous
        (fun _ => physical_conserved hg)⟩
    · filter_upwards [hi] with x hx using congrArg (conserved γ) hx
    · filter_upwards [hf'] with x hx using congrArg (conserved γ) hx
  · intro h γ L hg hL a b ha hb hS η hη
    obtain ⟨ε,T,he,hT,hsol⟩ := h γ L hg hL a b ha hb hS η hη
    refine ⟨ε,T,he,hT,?_⟩
    intro f hf
    obtain ⟨w,hu,hw,ht,hi,hf',hv,_⟩ := hsol f hf
    exact ⟨w,hu,hw,ht,hi,hf',hv⟩

end Glass.Boundary12
