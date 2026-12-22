import Completion12
import Unit12

/-! Every small BV profile on the unit or four-unit window, with the
constant reference tails, belongs to the domain for eight time units. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12 Interaction12 Walk12 Walk12.Chain StartRow12

variable {γ X H A D V M ε δ B e : ℝ} {K : Set Point} {f : Profile} {U : Path}

def extend (γ X : ℝ) (f : Profile) : Profile :=
  fun x => if x ∈ Ico 0 X then f x else reference γ

def seed (γ X : ℝ) (f : Profile) : Data := data γ (extend γ X f)

theorem extend_integrable (hf : Integrable f (dx X)) :
    Integrable (fun x => extend γ X f x - reference γ) := by
  have he : (fun x => extend γ X f x - reference γ) =
      (Ico (0:ℝ) X).indicator (fun x => f x-reference γ) := by
    funext x
    by_cases hx : x ∈ Ico (0:ℝ) X <;> simp [extend,hx]
  rw [he,integrable_indicator_iff measurableSet_Ico]
  have : IsFiniteMeasure (dx X) := by unfold dx; infer_instance
  rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  exact hf.sub (integrable_const (reference γ))

theorem seed_dist (hg : 1 < γ) (hk : IsCompact K) (hu : Actual γ X H δ B K U)
    (hf : Integrable f (dx X)) :
    dist (data γ (U 0)) (seed γ X f) = l1 X (U 0) f := by
  rw [seed,data_dist (hu.integrable_shift 0 (by norm_num)) (extend_integrable hf)]
  unfold whole l1 dx
  rw [← integral_Ico_eq_integral_Ioo,← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Ico (0:ℝ) X
  · simp [extend,hx]
  have he : x < 0 ∨ X ≤ x := by
    by_cases hh : x < 0
    · exact Or.inl hh
    exact Or.inr (le_of_not_gt fun h => hx ⟨le_of_not_gt hh,h⟩)
  simp [extend,hx,hu.initial_support hg hk he]

theorem resolve_actual (hg : 1 < γ) (hd : 0 ≤ δ) (hH : M ≤ H) {n : ℕ}
    (h : Resolved γ X δ M 2 A V D K n f e) :
    ∃ U : Path, Actual γ X H δ ((1/2:ℝ)^(n+1)*H) K U ∧ l1 X (U 0) f ≤ e := by
  obtain ⟨G,α,fi,de,C,r,hend,hr,he⟩ := h
  have hB : r.aux ≤ (1/2:ℝ)^(n+1)*H :=
    mul_le_mul_of_nonneg_left (hr.1.trans hH) (by positivity)
  obtain ⟨U,h₀,hu⟩ := r.evolves hend hg hd hr.1 hB
  exact ⟨U,⟨G,α,fi,de,C,M,n,r,hr.1,hH,hu⟩,by rw [h₀]; exact he⟩

theorem seed_domain (hg : 1 < γ) (hk : IsCompact K) (hf : Integrable f (dx X))
    (hH : M ≤ H) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, Resolved γ X (mesh n) M 2 A V D K n f (e n)) :
    Domain γ X H K 8 (seed γ X f) := by
  choose U hu hi using fun n => resolve_actual hg (Row.portion n).1.le hH (h n)
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)*H) atTop (𝓝 0) := by
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    simpa only [pow_succ,zero_mul] using (h₀.mul_const (1/2:ℝ)).mul_const H
  refine ⟨by norm_num,⟨⟨U,fun _ => 0,mesh,_,hu,fun _ => le_rfl,fun _ => by norm_num,
    by simpa only [zero_add] using hd.add hb,?_⟩⟩⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun i => (seed_dist hg hk (hu i) hf).le.trans (hi i)) he


def resize (a : SlabData) (s : ℝ) := {a with a := fun i => a.a i / s}

theorem coord {a : SlabData} {s : ℝ} (i : Fin a.m) :
    slabPos (resize a s) 0 i = slabPos a 0 i / s := by
  simp [slabPos,resize]

theorem resize_profile (γ : ℝ) (a : SlabData) {s : ℝ} (hs : 0 < s) :
    slabProfile γ (resize a s) 0 = fun x => slabProfile γ a 0 (s*x) := by
  funext x
  unfold slabProfile
  apply congrArg (slabState γ a)
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [coord (a := a) (s := s) i,div_le_iff₀' hs]
  have right (j : Fin a.m) : j ∈ Finset.univ.filter (fun k : Fin a.m => slabPos a 0 k ≤ s*x) ↔
      slabPos a 0 j ≤ s*x := by simp
  exact (right i).symm

theorem relaunch (H : Box γ D ε K) (hd : 0 < δ) {a : SlabData} {t s : ℝ}
    (hs : 0 < s) (hX : s*X = 4) (h : Start γ (δ/4) 4 K a t)
    (hm : (D+1)*mass a ≤ D*ε) :
    ∃ c v, Start γ δ X K c v ∧ mass c = mass a ∧ acoustic c = acoustic a ∧
      slabProfile γ c 0 = fun x => slabProfile γ a 0 (s*x) := by
  have hm' : StrictMono (slabPos (resize a s) 0) := by
    intro i j hij
    rw [coord (a := a) (s := s) i,coord (a := a) (s := s) j]
    exact div_lt_div_of_pos_right (h.clear 0 ⟨le_rfl,h.time⟩ hij) hs
  have hw (i : Fin (resize a s).m) : slabPos (resize a s) 0 i ∈ Icc (0:ℝ) X := by
    rw [coord (a := a) (s := s) i]
    obtain ⟨hu,hv⟩ := h.window i
    exact ⟨div_nonneg hu hs.le,(div_le_iff₀' hs).mpr (hv.trans_eq hX.symm)⟩
  rw [← resize_profile γ a hs]
  exact launch (b := resize a s) H hd h.tails hm h.physical
    (fun i => (h.legal i).2.2.2) (fun i => (h.legal i).1) hm' hw

theorem domains (hg : 1 < γ) (hk : IsCompact K) (hbox : Box γ D ε K) (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ X : ℝ, 0 < X → ∀ f : Profile,
      Near X (reference γ) η f → Domain γ X H K 8 (seed γ X f) := by
  obtain ⟨ρ,C,hρ,hC,solve⟩ := Walk12.Chain.resolve hbox hk
  have hD := hbox.lip.1
  have hε := hbox.small
  have hμ : 0 < min (min ρ H) ((2*D*ε)/(D+1)) := by positivity
  obtain ⟨η,B,J,hη,_,_,hp⟩ := StartRow12.prepare hbox hC.le hμ
  refine ⟨η,hη,?_⟩
  intro X hX f hf
  let s := 4/X
  have hs : 0 < s := by unfold s; positivity
  have hX' : s*X = 4 := div_mul_cancel₀ _ hX.ne'
  let g : Profile := fun x => f (x/s)
  have hnear : Near 4 (reference γ) η g := by
    rw [← hX']; exact scale_near hs hf
  obtain ⟨hcap,e,he,init⟩ := hp g hnear
  obtain ⟨⟨hM,hH'⟩,hsmall⟩ := (show (2*B*full γ g ≤ ρ ∧ 2*B*full γ g ≤ H) ∧
      2*B*full γ g ≤ (2*D*ε)/(D+1) from by simpa only [le_min_iff] using hcap)
  refine seed_domain (A := J*moving γ g) (V := J*full γ g) (D := D)
    hg hk hf.1 hH' (e := fun n => e n/s) (by simpa using he.div_const s) ?_
  intro n
  have hd := (Row.portion n).1
  obtain ⟨a,t,ha,hc,hm,hA,hV,herr⟩ := init n (mesh n/4) (by positivity)
  have hu : (D+1)*mass a ≤ D*ε := by
    have hu' := (le_div_iff₀' (by positivity : 0 < D+1)).mp (hm.trans hsmall)
    linarith only [hu']
  obtain ⟨b,v,hb,hm',hA',heq⟩ := relaunch hbox hd hs hX' ha hu
  refine solve n hd hb (by rw [hm']; exact hc) (by rw [hm']; exact hm.trans hM)
    (by rw [hm']; exact hm) (by rw [hA']; exact hA) (by rw [hm']; exact hV) ?_
  rw [le_div_iff₀' hs,← scale_l1 hs,hX',heq]
  simp only [mul_div_cancel₀ _ hs.ne']
  exact herr

end Glass.Cauchy12
