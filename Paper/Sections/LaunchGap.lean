import Paper.Sections.LaunchGapMotion
import Paper.Sections.OrdinaryLaunchWindow

/-! §8.3. Separation at launch implies the two d-family spacing
conditions. Neither conclusion needs a positive mass at the launch
instant, only positivity at the observation time. -/
noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace Glass
variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {p : State} {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ} {φ : ℝ → ℝ} {τ : κ → ℝ}

structure LaunchStarts (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (τ : κ → ℝ) :
    Prop where
  principal : ∀ i ∉ S, (∃ t ∈ Icc (τ i) H, 0 < F.d.m i t) → ∀ j ∈ S,
    meshWidth 0 N ≤ |F.d.X i (τ i) - F.d.X j (τ i)|
  batch : ∀ i ∉ S, ∀ j ∉ S, τ i = τ j → i ≠ j →
    (∃ t ∈ Icc (τ i) H, 0 < F.d.m i t) → (∃ t ∈ Icc (τ j) H, 0 < F.d.m j t) →
    meshWidth 0 N ≤ |F.d.X i (τ i) - F.d.X j (τ i)|

theorem LaunchMotion.gaps (hl : LaunchMotion γ F S τ) (hg : 1 < γ)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ha : MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y)
    (hp : PrincipalMotion γ F S) (hf : ∀ᵐ t ∂dx H, CenterFlow F t)
    (hb : TrialBand.BandBounds F.a F.d F.k V) (hv : V ≤ 1/24) (hs : LaunchStarts F S τ) :
    (∀ t ∈ Icc 0 H, ∀ i ∉ S, 0 < F.d.m i t → ∀ j ∈ S,
      (meshWidth 0 N - (meshWidth 0 N)^5)/2 ≤
        |F.d.X i t - (F.d.X j t - (meshWidth 0 N)^5)|) ∧
    ∀ t ∈ Icc 0 H, ∀ i ∉ S, ∀ j ∉ S, τ i = τ j → 0 < F.d.m i t → 0 < F.d.m j t →
      i ≠ j → meshWidth 0 N / 2 ≤ |F.d.X i t - F.d.X j t| := by
  let w := meshWidth 0 N
  have hw : 0 < w := ha.small.1
  constructor
  · intro t ht i hi hmi j hj
    have ht' : t ∈ Icc (τ i) H := ⟨hl.started hi ht hmi,ht.2⟩
    have h₀ := hs.principal i hi ⟨t,ht',hmi⟩ j hj
    have hgap : w-w^5 ≤ |launchEdge F S i (τ i)-launchEdge F S j (τ i)| := by
      simp only [launchEdge,hi,hj,↓reduceIte,sub_zero]
      have h := abs_add_le (F.d.X i (τ i)-(F.d.X j (τ i)-w^5)) (-(w^5))
      rw [show F.d.X i (τ i)-(F.d.X j (τ i)-w^5)+-(w^5) =
          F.d.X i (τ i) - F.d.X j (τ i) by ring,abs_neg,abs_of_pos (pow_pos hw 5)] at h
      exact sub_le_iff_le_add.mpr (h₀.trans h)
    have h := hl.separated hg hm ha hp hf hb hv (hl.time i hi) i j
      (Or.inr le_rfl) (Or.inl hj) hgap t ht'
    simpa [launchEdge,hi,hj,w] using
      (div_le_div_of_nonneg_right hgap (by norm_num : (0:ℝ) ≤ 2)).trans h
  intro t ht i hi j hj he hmi hmj hne
  have ht' : t ∈ Icc (τ i) H := ⟨hl.started hi ht hmi,ht.2⟩
  have hgap : w ≤ |launchEdge F S i (τ i)-launchEdge F S j (τ i)| := by
    simpa [launchEdge,hi,hj] using hs.batch i hi j hj he hne ⟨t,ht',hmi⟩ ⟨t,he ▸ ht',hmj⟩
  have h := hl.separated hg hm ha hp hf hb hv (hl.time i hi) i j
    (Or.inr le_rfl) (Or.inr he.ge) ((sub_le_self w (pow_nonneg hw.le 5)).trans hgap) t ht'
  simpa [launchEdge,hi,hj,w] using
    (div_le_div_of_nonneg_right hgap (by norm_num : (0:ℝ) ≤ 2)).trans h

theorem launch_geometry (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {S O : Finset κ} {y : ν → ℝ} {J : Finset (Fin L)}
      {φ : ℝ → ℝ} {τ : κ → ℝ},
      F.Valid γ (reference γ) c b →
      MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y →
      PrincipalMotion γ F S → (∀ᵐ t ∂dx H, CenterFlow F t) →
      LaunchMotion γ F S τ → LaunchStarts F S τ →
      (∀ t ∈ Icc 0 H, ∀ i ∉ S, 0 < F.d.m i t → ∀ j ∈ S,
        (meshWidth 0 N - (meshWidth 0 N)^5)/2 ≤
          |F.d.X i t - (F.d.X j t - (meshWidth 0 N)^5)|) ∧
      ∀ t ∈ Icc 0 H, ∀ i ∉ S, ∀ j ∉ S, τ i = τ j → 0 < F.d.m i t → 0 < F.d.m j t →
        i ≠ j → meshWidth 0 N / 2 ≤ |F.d.X i t - F.d.X j t| := by
  obtain ⟨η,_,_,_,hη,_,_,_,ht⟩ := total hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min (η/11) (1/264),by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F S O y J φ τ hv hm hp hf hl hs
  obtain ⟨hbη,hb₁⟩ := le_min_iff.mp hb.2
  have hb₀ := hb.1
  have h₀ := (hv.init.bounds ⟨hb.1.le,by linarith⟩ hc.2).2
  norm_num at h₀
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have hbound := (ht (11*b) ⟨by positivity,by linarith⟩ hv.motion hd hv.eq h₀).1.bands
  exact hl.gaps hg hv.motion hm hp hf hbound (by linarith) hs

theorem launch_gap (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {S O : Finset κ} {y : ν → ℝ} {J : Finset (Fin L)}
      {φ : ℝ → ℝ} {τ : κ → ℝ},
      F.Valid γ (reference γ) c b →
      MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y →
      PrincipalMotion γ F S → (∀ᵐ t ∂dx H, CenterFlow F t) →
      LaunchMotion γ F S τ → LaunchStarts F S τ →
      (∀ i ∈ Sᶜ, F.d.m i 0 = 0) →
      (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ i ∈ Sᶜ,
        (F.P t x).w i ≤ 4*√(meshWidth 0 N)*(∑ j with τ j = τ i, (F.P t x).w j)) →
      (∀ t ∈ Icc 0 H, ∀ i ∉ S, 0 < F.d.m i t → ∀ j ∈ S,
        (meshWidth 0 N - (meshWidth 0 N)^5)/2 ≤
          |F.d.X i t - (F.d.X j t - (meshWidth 0 N)^5)|) ∧
      LaunchSteps F S ∧ OrdinarySpeed γ F S := by
  obtain ⟨ε,hε,hgaps⟩ := launch_geometry hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ ν _ _ L N n F S O y J φ τ hv hm hp hf hl hs hz hw
  obtain ⟨hmixed,hbatch⟩ := hgaps b hb c hc hv hm hp hf hl hs
  refine ⟨hmixed,?_,hl.ordinarySpeed⟩
  let g : κ → ↥(Finset.univ.image τ) := fun i => ⟨τ i,Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩
  have he (i j : κ) : g i = g j ↔ τ i = τ j := Subtype.ext_iff
  refine ⟨hz,↥(Finset.univ.image τ),inferInstance,g,?_,?_⟩
  · simpa only [he] using hw
  intro t htm i hi j hj hij
  exact hbatch t htm i (Finset.mem_compl.mp hi) j (Finset.mem_compl.mp hj) ((he i j).mp hij)

end Glass
