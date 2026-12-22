import Paper.Sections.RateSupport
import Paper.Sections.SpatialReconstruction
import Paper.Sections.StateInverse
import Paper.Sections.GroupGeometry
import Paper.Sections.TrialEntropyWeak

/-! §7, (7.2)–(7.3). Reconstruct the physical gas state from the
translated trial bands and prescribed mean before solving the mean ODE. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t w V : ℝ} {L : ℕ} {κ ν : Type} {H₀ : ℝ → ℝ}

theorem stateMatrixInverse_right (hg : 1 < γ) {h v s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    stateMatrix γ (stateMatrixInverse γ (triGroup h v s)) = triGroup h v s := by
  have ha := (alpha_bounds hg).1.ne'
  have hc := (sqrt_pos.mpr (one_pos.trans hg)).ne'
  change stateMatrix γ (gasState γ ((log h - beta γ * log s)/alpha γ) (v/√γ) (log s)) = _
  rw [stateMatrix,gasState_pressure hg,log_exp,gasState_entropy hg]
  change gasMatrix γ ((log h - beta γ * log s)/alpha γ) (v/√γ) (log s) = _
  rw [gasMatrix,gasH,mul_div_cancel₀ _ ha,sub_add_cancel,exp_log hh,
    mul_div_cancel₀ _ hc,exp_log hs]

def spatialMass (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H)
    (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) (t : ℝ) : Labels (Fin L) κ ν → ℝ :=
  Sum.elim (Sum.elim
    (blendMass (groupWeight H₀ w (fun l => a.X l 0) t) (fun l => a.m l t))
    (fun i => if i ∈ S then d.m i t else 0)) (fun _ => 0)

def spatialField (γ : ℝ) (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H)
    (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) (t : ℝ) (n : Labels (Fin L) κ ν) : GasMatrix :=
  let m := spatialMass a d H₀ w S t n
  Sum.elim (Sum.elim (fun _ => shockField γ (-1) m) (fun _ => shockField γ 1 m))
    (fun _ => gasGenerator γ 0 (-1) 0) n

variable {a : TrialBand (Fin L) .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {S : Finset κ}

theorem spatialField_ordinary (hg : 1 < γ) {i : κ} (hi : i ∉ S) :
    spatialField (ν := ν) γ a d H₀ w S t (ld i) = gasGenerator γ (-1) 0 (-1) := by
  change shockField γ 1 (if i ∈ S then d.m i t else 0) = _
  rw [ite_eq_right hi,(generator_zero hg).2]

private theorem spatialMass_left (hc : IsCutProfile H₀) (ht : t ∈ Icc 0 H)
    (l : Fin L) : spatialMass (ν := ν) a d H₀ w S t (la l) ∈ Icc 0 (a.total t) := by
  have hsum : (∑ i, a.m i t) ≤ a.total t :=
    Finset.sum_le_sum fun i _ => (a.running ht i).2 t (right_mem_Icc.mpr ht.1)
  refine Icc_subset_Icc_right hsum (blendMass_bounds
    (p := groupWeight H₀ w (fun i => a.X i 0) t) ?_ (fun i => a.pos i t ht) l)
  intro i j
  unfold groupWeight cutArray
  split
  · exact right_mem_Icc.mpr zero_le_one
  exact cutWeight_range hc _ _ _

private theorem spatialMass_right [Fintype κ] (ht : t ∈ Icc 0 H) (i : κ) :
    spatialMass (ν := ν) a d H₀ w S t (ld i) ∈ Icc 0 (d.total t) := by
  change (if i ∈ S then d.m i t else 0) ∈ Icc 0 (d.total t)
  split
  · exact ⟨d.pos i t ht,((d.running ht i).2 t (right_mem_Icc.mpr ht.1)).trans
      (Finset.single_le_sum (f := fun j => runningMass (d.m j) t)
        (fun j _ => (d.running ht j).1) (Finset.mem_univ i))⟩
  exact left_mem_Icc.mpr (d.nonneg_total ht)

variable [Fintype κ] [Fintype ν]

theorem spatialField_label (hc : IsCutProfile H₀) (ht : t ∈ Icc 0 H)
    (hm : bandsMass a d k t ≤ 1) (n : Labels (Fin L) κ ν) :
    LabelField γ (spatialField γ a d H₀ w S t n) := by
  unfold bandsMass at hm
  rcases n with (l|i)|r
  · refine Or.inr ⟨-1,Or.inl rfl,spatialMass (ν := ν) a d H₀ w S t (la l),?_,rfl⟩
    exact Icc_subset_Icc_right (by linarith only [hm,d.nonneg_total ht,k.nonneg_total ht] :
      a.total t ≤ 1) (spatialMass_left hc ht l)
  · refine Or.inr ⟨1,Or.inr rfl,spatialMass (ν := ν) a d H₀ w S t (ld i),?_,rfl⟩
    exact Icc_subset_Icc_right (by linarith only [hm,a.nonneg_total ht,k.nonneg_total ht] :
      d.total t ≤ 1) (spatialMass_right ht i)
  exact Or.inl rfl

def spatialR (γ : ℝ) (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) (t x : ℝ) :=
  mixR (fun i => bandsQ a d k t i x) (spatialField γ a d H₀ w S t)

def SpatialSlice (R : ℝ → GasMatrix) (A : GasMatrix) (Z : ℝ → GasMatrix) : Prop :=
  (∀ x, HasDerivAt Z (Z x * R x) x) ∧ (∫ x in Ioo (0:ℝ) 1, Z x) = A

structure Reconstructed (γ : ℝ) (R : ℝ → GasMatrix) (A : GasMatrix) (B : ℝ)
    (u : Profile) : Prop where
  physical : ∀ x, Physical γ (u x)
  slice : SpatialSlice R A (stateMatrix γ ∘ u)
  bound : ∀ x, ‖stateMatrix γ (u x) - A‖ ≤ B
  unique : ∀ Z, SpatialSlice R A Z → Z = stateMatrix γ ∘ u

theorem Reconstructed.unique_state {R : ℝ → GasMatrix} {A : GasMatrix} {B : ℝ}
    {u v : Profile} (hr : Reconstructed γ R A B u) (hg : 1 < γ)
    (hp : ∀ x, Physical γ (v x)) (hv : SpatialSlice R A (stateMatrix γ ∘ v)) :
    v = u := by
  funext x
  have he : stateMatrix γ (v x) = stateMatrix γ (u x) := congrFun (hr.unique _ hv) x
  exact (stateMatrixInverse_left hg (hp x)).symm.trans
    ((congrArg (stateMatrixInverse γ) he).trans (stateMatrixInverse_left hg (hr.physical x)))

/-- The constants depend only on the gas parameter and the reference,
independently of the slab, the finite label sets, the width, the translated
profiles and the choice of principal d labels. -/
theorem reconstruction (hg : 1 < γ) (p : State) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H : ℝ}
      (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
      (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) (A : ℝ → GasMatrix),
      IsCutProfile H₀ →
      (∀ t ∈ Icc 0 H, ∃ h v s, 0 < h ∧ 0 < s ∧ A t = triGroup h v s) →
      (∀ t ∈ Icc 0 H, ‖A t - stateMatrix γ p‖ ≤ 1) →
      ∀ V : ℝ, V ≤ δ → bandsMass a d k H ≤ 2*V →
      ∃ U : Path, ∀ t ∈ Icc 0 H,
        Reconstructed γ (spatialR γ a d k H₀ w S t) (A t) (C*V) (U t) := by
  obtain ⟨δ,C,hδ,hC,hr⟩ := spatial_reconstruction hg (stateMatrix γ p)
  refine ⟨min δ (1/2),C,by positivity,hC,?_⟩
  intro L κ ν _ _ H a d k H₀ w S A hc hA hp V hv hM
  have hex (t : ℝ) (ht : t ∈ Icc 0 H) :
      ∃ u : Profile, Reconstructed γ (spatialR γ a d k H₀ w S t) (A t) (C*V) u := by
    have hm := (bandsMass_mono a d k ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2).trans hM
    have hn : bandsMass a d k t ≤ 1 := hm.trans (by linarith only [(le_min_iff.mp hv).2])
    have hq := bandsQ_spec a d k ht
    obtain ⟨h,v,s,hh,hs,he⟩ := hA t ht
    have hnear := hp t ht
    rw [he] at hnear ⊢
    obtain ⟨Z,htri,hder,hmean,hbound,huniq⟩ := hr (bandsQ a d k t)
      (spatialField γ a d H₀ w S t) (spatialField_label hc ht hn)
      (fun i => (hq i).1) (fun i => (hq i).2.1) (fun i => (hq i).2.2)
      V ((bandsQ_mass a d k ht).trans hm) (le_min_iff.mp hv).1 h v s hh hs hnear
    let u : Profile := stateMatrixInverse γ ∘ Z
    have hu : stateMatrix γ ∘ u = Z := by
      funext x
      change stateMatrix γ (stateMatrixInverse γ (Z x)) = Z x
      obtain ⟨a,b,c,ha,hc,heq⟩ := htri x
      rw [heq,stateMatrixInverse_right hg ha hc]
    refine ⟨u,fun x => gasState_physical hg _ _ _,?_,?_,?_⟩
    · rw [hu]
      exact ⟨hder,hmean⟩
    · intro x
      change ‖(stateMatrix γ ∘ u) x - _‖ ≤ _
      rw [hu]
      exact hbound x
    · intro W hw
      rw [hu]
      exact huniq W hw.1 hw.2
  refine ⟨fun t => if h : t ∈ Icc 0 H then (hex t h).choose else const p,?_⟩
  intro t ht
  simp only [dite_eq_left ht]
  exact (hex t ht).choose_spec

theorem bandsMass_initial (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) :
    bandsMass a d k 0 = (∑ l, a.m l 0) + (∑ i, d.m i 0) + (∑ r, k.m r 0) := by
  simp [bandsMass,TrialBand.total,runningMass]

theorem reconstruction_initial (hg : 1 < γ) (p : State) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H : ℝ}
      (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
      (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) (A : ℝ → GasMatrix),
      IsCutProfile H₀ →
      (∀ t ∈ Icc 0 H, ∃ h v s, 0 < h ∧ 0 < s ∧ A t = triGroup h v s) →
      (∀ t ∈ Icc 0 H, ‖A t - stateMatrix γ p‖ ≤ 1) →
      let V := (∑ l, a.m l 0) + (∑ i, d.m i 0) + (∑ r, k.m r 0)
      V ≤ δ → bandsMass a d k H ≤ 2*V →
      ∃ U : Path, ∀ t ∈ Icc 0 H,
        Reconstructed γ (spatialR γ a d k H₀ w S t) (A t) (C*V) (U t) := by
  obtain ⟨δ,C,hδ,hC,hr⟩ := reconstruction hg p
  refine ⟨δ,C,hδ,hC,?_⟩
  intro L κ ν _ _ H a d k H₀ w S A hc hA hp V
  exact hr a d k H₀ w S A hc hA hp V

/-- A representative bounded everywhere and equal to the derivative
almost everywhere. The value on the exceptional set does not enter (7.3). -/
def spatialSpeed (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) (t : ℝ) (n : Labels (Fin L) κ ν) : ℝ :=
  let v := deriv (fun s => bandsCenter a d k s n) t
  match n with
  | .inl _ => if |v| ≤ 2 then v else 0
  | .inr _ => 0

omit [Fintype κ] [Fintype ν] in
theorem spatialSpeed_le (t : ℝ) (n : Labels (Fin L) κ ν) :
    |spatialSpeed a d k t n| ≤ 2 := by
  rcases n with n|n
  · simp only [spatialSpeed]
    split
    · assumption
    norm_num
  norm_num [spatialSpeed]

omit [Fintype κ] [Fintype ν] in
theorem spatialSpeed_deriv (n : Labels (Fin L) κ ν) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      HasDerivAt (fun s => bandsCenter a d k s n) (spatialSpeed a d k t n) t := by
  rcases n with (l|i)|r
  · filter_upwards [a.speed l] with t h
    obtain ⟨u,hu,hd⟩ := h
    change u ∈ Icc (1/2:ℝ) 2 at hu
    change HasDerivAt (a.X l) (if |deriv (a.X l) t| ≤ 2 then deriv (a.X l) t else 0) t
    rw [hd.deriv,ite_eq_left (abs_le.mpr ⟨by linarith only [hu.1],hu.2⟩)]
    exact hd
  · filter_upwards [d.speed i] with t h
    obtain ⟨u,hu,hd⟩ := h
    change u ∈ Icc (-2:ℝ) (-1/2) at hu
    change HasDerivAt (d.X i) (if |deriv (d.X i) t| ≤ 2 then deriv (d.X i) t else 0) t
    rw [hd.deriv,ite_eq_left (abs_le.mpr ⟨hu.1,by linarith only [hu.2]⟩)]
    exact hd
  filter_upwards [k.speed r] with t h
  obtain ⟨u,hu,hd⟩ := h
  change u = 0 at hu
  subst u
  exact hd

def spatialPhi (γ : ℝ) (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) :=
  trialPhi (bandsQ a d k) (spatialSpeed a d k) (spatialField γ a d H₀ w S)

theorem spatialPhi_ae :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ x,
      spatialPhi γ a d k H₀ w S t x =
      ∑ i, (deriv (fun s => bandsCenter a d k s i) t * bandsQ a d k t i x) •
        spatialField γ a d H₀ w S t i := by
  have h : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i,
      HasDerivAt (fun s => bandsCenter a d k s i) (spatialSpeed a d k t i) t :=
    ae_all_iff.mpr (fun i => spatialSpeed_deriv i)
  filter_upwards [h] with t ht x
  unfold spatialPhi trialPhi mixPhi
  exact Finset.sum_congr rfl fun i _ => by rw [(ht i).deriv]

/-- The remaining equations in (7.3) on the prescribed mean. -/
def SpatialMean (γ : ℝ) (p : State) (a : TrialBand (Fin L) .a H)
    (d : TrialBand κ .d H) (k : TrialBand ν .k H) (H₀ : ℝ → ℝ) (w : ℝ)
    (S : Finset κ) (A : ℝ → GasMatrix) (U : Path) : Prop :=
  A 0 = stateMatrix γ p ∧ AbsolutelyContinuousOnInterval A 0 H ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv A t =
    -(∫ x in (0:ℝ)..1, stateMatrix γ (U t x) * spatialPhi γ a d k H₀ w S t x)

theorem SpatialMean.motion {p : State} {A : ℝ → GasMatrix} {U : Path} {B : ℝ}
    (hm : SpatialMean γ p a d k H₀ w S A U) (hc : IsCutProfile H₀)
    (hr : ∀ t ∈ Icc 0 H, Reconstructed γ (spatialR γ a d k H₀ w S t) (A t) B (U t)) :
    BookMotion a d k γ p U A (spatialSpeed a d k) (spatialMass a d H₀ w S)
      (spatialField γ a d H₀ w S) :=
  ⟨fun t ht => (hr t ht).physical,fun t _ => spatialSpeed_le t,
    fun _ ht l => ⟨spatialMass_left hc ht l,rfl⟩,
    fun _ ht i => ⟨spatialMass_right ht i,rfl⟩,fun _ _ _ => ⟨rfl,rfl⟩,
    fun t ht => (hr t ht).slice.2,hm.1,hm.2.1,hm.2.2,fun t ht => (hr t ht).slice.1⟩

end Glass
