import Average12
import Bands12
import Paper.Sections.Joint

/-! §5: fixed launch offsets at fixed strengths. We also expose the
continuous update for use on larger simultaneous parameter domains. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Glass.Launch12
open Average12

def offsets (n : ℕ) : Set (Fin n → ℝ) :=
  Icc 0 (fun _ => 1/2) ∩ {z | Monotone z}

def width (n : ℕ) (b : ℝ) := b^2/((n:ℝ)+1)

theorem offsets_geometry (n : ℕ) :
    IsCompact (offsets n) ∧ Convex ℝ (offsets n) ∧ (offsets n).Nonempty := by
  refine ⟨isCompact_Icc.inter_right isClosed_monotone,?_,?_⟩
  · apply Convex.inter (convex_Icc _ _)
    intro f hf g hg a d ha hd _ i j hij
    change Monotone f at hf
    change Monotone g at hg
    exact add_le_add (mul_le_mul_of_nonneg_left (hf hij) ha)
      (mul_le_mul_of_nonneg_left (hg hij) hd)
  · exact ⟨0,⟨le_rfl,fun _ => by change (0:ℝ) ≤ 1/2; norm_num⟩,
      fun _ _ _ => le_rfl⟩

variable {n : ℕ}

theorem offset_fixed (Z : ↥(offsets n) → Fin n → ℝ) (hz : Continuous Z)
    (hm : ∀ a, StrictMono (Z a)) (hr : ∀ a i, Z a i ∈ Ioo (0:ℝ) (1/4)) :
    ∃ a : ↥(offsets n), Z a = a.val := by
  obtain ⟨hc,hv,hn⟩ := offsets_geometry n
  have hsub (a) : Z a ∈ offsets n :=
    ⟨⟨fun i => (hr a i).1.le,fun i => (hr a i).2.le.trans (by norm_num)⟩,(hm a).monotone⟩
  obtain ⟨a,ha⟩ := brouwer hc hv hn (fun a => ⟨Z a,hsub a⟩) (hz.subtype_mk hsub)
  exact ⟨a,congrArg Subtype.val ha⟩

/-- Input bounds on the trial family. No fixed point or marker trajectories
are required. The strip includes the extra width of the left window. -/
structure Data {A : Type*} [TopologicalSpace A] (γ b B : ℝ) (x : Fin n → ℝ)
    (X : A → ℝ → ℝ) (C : A → ℝ → ℝ → ℝ) : Prop where
  speed : ∀ a, Marker12.Speed (4/3) (chi γ b - b/32) (chi γ b + b/32) (X a)
  zero : ∀ a, X a 0 = 0
  cont : Continuous X
  interior : ∀ i, x i ∈ Ioo (0:ℝ) 1
  order : StrictMono x
  meas : ∀ a, Measurable (Function.uncurry (C a))
  bound : ∀ a t, t ∈ Icc (0:ℝ) (4/3) → ∀ᵐ u, |C a t u| ≤ B
  diff : ∀ a z, Integrable (discrepancy C a z) (spacetime (4/3))
  limit : ∀ a, Tendsto (fun z => ∫ w, discrepancy C a z w ∂spacetime (4/3)) (𝓝 a) (𝓝 0)
  strip : ∀ a t, t ∈ Icc (0:ℝ) (4/3) → ∀ᵐ u, X a t - u ∈ Ioo 0 (1/4+width n b) →
    |C a t u - chi γ (2*b)| ≤ b/32

def Markers (b : ℝ) (x : Fin n → ℝ) (X : ℝ → ℝ) (C : ℝ → ℝ → ℝ)
    (s : Fin n → ℝ) (Y : Fin n → ℝ → ℝ) : Prop :=
  StrictMono s ∧ StrictMono (fun i => -Y i 0) ∧
  (∀ i j, i < j → ∀ t ∈ Icc 0 (s i), Y j t < Y i t) ∧
  ∀ i, s i ∈ Ioo (0:ℝ) (4/3) ∧ X (s i) = x i ∧
    MarkerFlow (4/3) (fun t => mean (width n b) (C t)) (Y i) ∧ Y i (s i) = x i ∧
    -Y i 0 ∈ Ioo (0:ℝ) (1/4) ∧
    ∀ t ∈ Icc 0 (s i), (b/16)*(s i-t) ≤ X t-Y i t ∧
      X t-Y i t ≤ 2*b*(s i-t) ∧ X t-Y i t < 1/4

theorem launch_family {γ : ℝ} (hg : 1 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {A : Type*} [TopologicalSpace A] {m : ℕ} {b B : ℝ}
    {x : Fin m → ℝ} {X : A → ℝ → ℝ} {C : A → ℝ → ℝ → ℝ},
    0 < b → b ≤ ε → Data γ b B x X C →
    ∃ (s : A → Fin m → ℝ) (Y : A → Fin m → ℝ → ℝ),
      Continuous s ∧ Continuous Y ∧ Continuous (fun a i => -Y a i 0) ∧
      ∀ a, Markers b x (X a) (C a) (s a) (Y a) := by
  obtain ⟨ε,hε,hbands⟩ := New12.marker_bands hg
  refine ⟨ε,hε,?_⟩
  intro A inst m b B x X C hb hb' h
  obtain ⟨hl,hlp,hpq,hqu,hlo,hhi,hsmall⟩ := hbands b hb hb'
  have hν : 0 < width m b := by unfold width; positivity
  have hx (i) : x i ∈ Ioc (0:ℝ) ((chi γ b - b/32)*(4/3)) :=
    ⟨(h.interior i).1,by linarith only [(h.interior i).2,hl]⟩
  obtain ⟨s,Y,hs,hy,hz,ht⟩ := average_launch hν (by norm_num : (0:ℝ) ≤ 4/3)
    (by linarith only [hl] : 0 < chi γ b - b/32) hlp hpq hqu hsmall h.speed h.zero
    h.cont hx h.order h.meas h.bound h.diff h.limit (by
      intro a t ha
      filter_upwards [h.strip a t ha] with u hu hmem
      obtain ⟨hu₁,hu₂⟩ := abs_le.mp (hu hmem)
      constructor <;> linarith only [hu₁,hu₂])
  refine ⟨s,Y,hs,hy,hz,?_⟩
  intro a
  obtain ⟨hs',hz',ho,hh⟩ := ht a
  refine ⟨hs',hz',ho,?_⟩
  intro i
  obtain ⟨ht',he,hflow,he',hr,hgap⟩ := hh i
  have hlt : s a i < 4/3 := by
    have h₁ := (h.speed a 0 ⟨le_rfl,by norm_num⟩ _ (Ioc_subset_Icc_self ht') ht'.1.le).1
    rw [h.zero a,sub_zero,sub_zero,he] at h₁
    apply lt_of_le_of_ne ht'.2
    intro hbad
    rw [hbad] at h₁
    linarith only [hl,h₁,(h.interior i).2]
  refine ⟨⟨ht'.1,hlt⟩,he,hflow,he',hr,?_⟩
  intro t hmem
  obtain ⟨h₁,h₂,h₃⟩ := hgap t hmem
  have hnn := sub_nonneg.mpr hmem.2
  exact ⟨(mul_le_mul_of_nonneg_right hlo hnn).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right hhi hnn),h₃⟩

/-- A self-consistent trial for any fixed list of trailer strengths. -/
theorem self_consistent {γ : ℝ} (hg : 1 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {m : ℕ} {b B : ℝ} {x : Fin m → ℝ}
    {X : ↥(offsets m) → ℝ → ℝ} {C : ↥(offsets m) → ℝ → ℝ → ℝ},
    0 < b → b ≤ ε → Data γ b B x X C →
    ∃ (z : ↥(offsets m)) (s : Fin m → ℝ) (Y : Fin m → ℝ → ℝ),
      Markers b x (X z) (C z) s Y ∧ (∀ i, -Y i 0 = z.val i) ∧
      StrictMono z.val ∧ ∀ i, z.val i ∈ Ioo (0:ℝ) (1/4) := by
  obtain ⟨ε,hε,H⟩ := launch_family hg
  refine ⟨ε,hε,?_⟩
  intro m b B x X C hb hb' h
  obtain ⟨s,Y,_,_,hz,ht⟩ := H hb hb' h
  obtain ⟨z,he⟩ := offset_fixed (fun a i => -Y a i 0) hz
    (fun a => (ht a).2.1) (fun a i => ((ht a).2.2.2 i).2.2.2.2.1)
  refine ⟨z,s z,Y z,ht z,fun i => congrFun he i,?_,?_⟩
  · rw [← he]
    exact (ht z).2.1
  · rw [← he]
    exact fun i => ((ht z).2.2.2 i).2.2.2.2.1

/-- Internal edges of the uniform grid of n+1 cells. -/
def edges (n : ℕ) (i : Fin n) : ℝ := ((i.val:ℝ)+1)/((n:ℝ)+1)

theorem edges_valid (n : ℕ) :
    (∀ i, edges n i ∈ Ioo (0:ℝ) 1) ∧ StrictMono (edges n) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  constructor
  · intro i
    unfold edges
    refine ⟨by positivity,(div_lt_iff₀ hn).mpr ?_⟩
    rw [one_mul]
    exact add_lt_add_left (by exact_mod_cast i.isLt) _
  intro i j hij
  have hij' : i.val < j.val := hij
  exact div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast hij' : (i.val:ℝ) < j.val) _) hn

/-- Sufficient scale for the middle-half margin. Taking an error integral
at most ν gives D ≤ 4ν in Forward12.marked_tracking. -/
theorem width_small (n : ℕ) {b D : ℝ} (hb : 0 < b) (hb' : b ≤ 1/1024)
    (hD : D ≤ 4*width n b) :
    D/(b/16) < 1/(8*((n:ℝ)+1)) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  refine (div_le_div_of_nonneg_right hD (by positivity)).trans_lt ?_
  unfold width
  field_simp
  nlinarith only [hb,hb']

end Glass.Launch12

