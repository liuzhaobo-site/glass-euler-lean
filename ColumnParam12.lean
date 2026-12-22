import MeshRate12

/-! Parameter dependence of the translated shapes and of the actual
principal and ordinary columns in the finite system. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H} {Z : X → ℝ → GasMatrix}

structure ParamBand (A : X → TrialBand ι i H) : Prop where
  path : ∀ l, Continuous (fun z : X × ℝ => (A z.1).X l z.2)
  mass : ∀ l, Continuous (fun z : X × ℝ => (A z.1).m l z.2)
  shape : ∀ v u, (A v).φ = (A u).φ

structure Profiles (γ : ℝ) (G : X → MeshRun (Fin L) κ ν N n H) : Prop where
  plus : ParamBand (fun v => (G v).a)
  minus : ParamBand (fun v => (G v).d)
  fixed : ParamBand (fun v => (G v).k)
  state : Continuous (fun z : X × ℝ × ℝ => stateMatrix γ ((G z.1).U z.2.1 z.2.2))

theorem paramInverse (hz : Continuous (Function.uncurry Z))
    (hu : ∀ v x, IsUnit (Z v x)) :
    Continuous (fun z : X × ℝ => (Z z.1 z.2)⁻¹) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact continuous_iff_continuousAt.mpr fun z =>
    (differentiableAt_inverse (𝕜 := ℝ) (hu z.1 z.2)).continuousAt.comp (f := Function.uncurry Z) hz.continuousAt

namespace ParamBand
variable (p : ParamBand A)
include p

theorem paths (l : ι) (s : ℝ) : Continuous (fun v => (A v).X l s) :=
  (p.path l).comp (continuous_id.prodMk continuous_const)

theorem masses (l : ι) (s : ℝ) : Continuous (fun v => (A v).m l s) :=
  (p.mass l).comp (continuous_id.prodMk continuous_const)

theorem translated (l : ι) :
    Continuous (fun z : X × ℝ × ℝ => (A z.1).φ l (z.2.2 - (A z.1).X l z.2.1)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have he : (fun w : X × ℝ × ℝ => (A w.1).φ l (w.2.2 - (A w.1).X l w.2.1)) =
      (fun w : X × ℝ × ℝ => (A z.1).φ l (w.2.2 - (A w.1).X l w.2.1)) := by
    funext w
    rw [p.shape w.1 z.1]
  rw [he]
  exact (((A z.1).shape l).comp (continuous_snd.snd.sub
    ((p.path l).comp (continuous_fst.prodMk continuous_snd.fst)))).continuousAt

theorem density (l : ι) :
    Continuous (fun z : X × ℝ × ℝ => (A z.1).labelDensity z.2.1 z.2.2 l) :=
  ((p.mass l).comp (continuous_fst.prodMk continuous_snd.fst)).mul (p.translated l)

theorem shift (l : ι) (s : ℝ) :
    Continuous (fun z : X × ℝ => (A z.1).φ l (z.2 - (A z.1).X l s)) :=
  (p.translated l).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

variable [CompactSpace X]

theorem support (l : ι) (s : ℝ) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ v x, x ∉ K → (A v).φ l (x - (A v).X l s) = 0 := by
  rcases isEmpty_or_nonempty X with h|hv
  · exact ⟨∅,isCompact_empty,fun u => isEmptyElim u⟩
  let v := Classical.choice hv
  let f := fun z : X × ℝ => (A z.1).X l s + z.2
  refine ⟨f '' (univ ×ˢ tsupport ((A v).φ l)),
    (isCompact_univ.prod ((A v).compact l)).image
      (((p.paths l s).comp continuous_fst).add continuous_snd),?_⟩
  intro u x hx
  rw [p.shape u v]
  by_contra hn
  exact hx ⟨(u,x - (A u).X l s),⟨mem_univ _,subset_closure hn⟩,by simp [f]⟩

theorem ordinary (hz : Continuous (Function.uncurry Z))
    (hu : ∀ v x, IsUnit (Z v x)) (l : ι) (s : ℝ) (R : GasMatrix) :
    Continuous (fun v => ordinaryColumn (Z v) (fun x => (A v).φ l (x - (A v).X l s)) R) := by
  obtain ⟨K,hK,hout⟩ := p.support l s
  unfold ordinaryColumn
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hK
  · exact ((hz.mul ((p.shift l s).smul continuous_const)).mul
      (paramInverse hz hu)).continuousOn
  intro v x _ hx
  simp [hout v x hx]

theorem principal [Fintype ι] [DecidableEq ι] (hg : 1 < γ) (ε : ℝ)
    (hz : Continuous (Function.uncurry Z)) (hu : ∀ v x, IsUnit (Z v x))
    {P : X → ι → ι → ℝ} (hp : ∀ i j, Continuous (fun v => P v i j)) (l : ι) (s : ℝ) :
    Continuous (fun v => principalColumn γ ε (Z v) (P v) (fun j => (A v).m j s)
      (fun j x => (A v).φ j (x - (A v).X j s)) l) := by
  let m := fun v j => (A v).m j s
  let f := fun v j x => (A v).φ j (x - (A v).X j s)
  have hb (i) : Continuous (fun z : X × ℝ => blendMass (P z.1) (m z.1) i) :=
    continuous_finsetSum _ fun j _ => ((hp i j).mul (p.masses j s)).comp continuous_fst
  have hf := (shockField_smooth hg ε).continuous
  have hd := (shockField_smooth hg ε).continuous_deriv (by simp)
  have hc : Continuous (fun z : X × ℝ => blendColumn γ ε (P z.1) (f z.1) (m z.1) l z.2) := by
    apply ((p.shift l s).smul (hf.comp (hb l))).add
    exact continuous_finsetSum _ fun i _ =>
      ((((p.masses i s).comp continuous_fst).mul (p.shift i s)).mul
        ((hp i l).comp continuous_fst)).smul (hd.comp (hb i))
  choose K hK hout using fun i => p.support i s
  change Continuous (fun v => principalColumn γ ε (Z v) (P v) (m v) (f v) l)
  unfold principalColumn
  simp_rw [fun v x => (blendField_partial hg ε (P v) (f v) (m v) l x).deriv]
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (isCompact_iUnion hK)
  · exact ((hz.mul hc).mul (paramInverse hz hu)).continuousOn
  intro v x _ hx
  have hn (i) : f v i x = 0 := hout i v x (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩))
  simp [blendColumn,hn]

end ParamBand

def rawR (γ : ℝ) (G : X → MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (e : Labels (Fin L) κ ν) (z : X × ℝ) : GasMatrix :=
  let F := G z.1
  Sum.elim (Sum.elim
    (fun l => shockField γ (-1)
      (blendMass (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) z.2)
        (fun i => F.a.m i z.2) l))
    (fun i => shockField γ 1 (if i ∈ S then F.d.m i z.2 else 0)))
    (fun _ => gasGenerator γ 0 (-1) 0) e

namespace Profiles
variable (p : Profiles γ G)
include p

omit [Fintype κ] [Fintype ν] in
theorem centers : Continuous (fun v i => (G v).a.X i 0) :=
  continuous_pi fun i => p.plus.paths i 0

omit [Fintype κ] [Fintype ν] in
theorem densities (e : Labels (Fin L) κ ν) : Continuous (trialQ G e) := by
  rcases e with (l|i)|k
  · exact p.plus.density l
  · exact p.minus.density i
  · exact p.fixed.density k

omit [Fintype κ] [Fintype ν] in
theorem generators (hg : 1 < γ) (hc : IsCutProfile H₀)
    (S : Finset κ) (e : Labels (Fin L) κ ν) :
    Continuous (fun z => rawR γ G H₀ S e z) := by
  rcases e with (l|i)|k
  · apply (shockField_smooth hg (-1)).continuous.comp
      (f := fun z : X × ℝ =>
        blendMass (groupWeight H₀ (meshWidth 0 N) (fun i => (G z.1).a.X i 0) z.2)
          (fun i => (G z.1).a.m i z.2) l)
    exact continuous_finsetSum _ fun j _ => ((groupWeight_continuous hc _ l j).comp
        ((p.centers.comp continuous_fst).prodMk continuous_snd)).mul (p.plus.mass j)
  · by_cases hi : i ∈ S
    · simp only [rawR,Sum.elim_inl,Sum.elim_inr,ite_eq_left hi]
      exact (shockField_smooth hg 1).continuous.comp (p.minus.mass i)
    simp only [rawR,Sum.elim_inl,Sum.elim_inr,ite_eq_right hi]
    exact continuous_const
  · exact continuous_const

omit [Fintype κ] [Fintype ν] in
theorem sliceState (s : ℝ) :
    Continuous (fun z : X × ℝ => stateMatrix γ ((G z.1).U s z.2)) :=
  p.state.comp' (f := fun z : X × ℝ => (z.1,s,z.2)) (by fun_prop)

omit [Fintype κ] [Fintype ν] in
theorem weights (hc : IsCutProfile H₀) (w s : ℝ) (l j : Fin L) :
    Continuous (fun v => groupWeight H₀ w (fun i => (G v).a.X i 0) s l j) :=
  (groupWeight_continuous hc w l j).comp'
    (f := fun v => ((fun i => (G v).a.X i 0),s))
    (p.centers.prodMk (continuous_const (y := s)))

omit [Fintype ν] in
theorem columns [CompactSpace X] (hg : 1 < γ) (hc : IsCutProfile H₀)
    (S : Finset κ) (s : ℝ) (e : Labels (Fin L) κ ν) :
    Continuous (fun v => meshColumns γ (G v) H₀ S s e) := by
  let Z := fun v x => stateMatrix γ ((G v).U s x)
  have hz : Continuous (Function.uncurry Z) := p.sliceState s
  have hu (v x) : IsUnit (Z v x) := gasMatrix_isUnit _ _ _ _
  rcases e with (l|i)|k
  · simp only [meshColumns,Sum.elim_inl]
    exact p.plus.principal hg (-1) (Z := Z) hz hu
      (P := fun v => groupWeight H₀ (meshWidth 0 N) (fun i => (G v).a.X i 0) s)
      (p.weights hc (meshWidth 0 N) s) l s
  · by_cases hi : i ∈ S
    · simp only [meshColumns,Sum.elim_inl,Sum.elim_inr,ite_eq_left hi]
      exact p.minus.principal hg 1 hz hu
        (P := fun _ i j => if i = j then 1 else 0) (fun _ _ => continuous_const) i s
    · simp only [meshColumns,Sum.elim_inl,Sum.elim_inr,ite_eq_right hi]
      exact p.minus.ordinary hz hu i s (gasGenerator γ (-1) 0 (-1))
  · simp only [meshColumns,Sum.elim_inr]
    exact p.fixed.ordinary hz hu k s (gasGenerator γ 0 (-1) 0)

end Profiles


end RateMap
end Glass.Reverse12.Weighted

