import TrialParam12

/-! Instantiate the mesh coefficient solver with the signed path family. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 55000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H} {Z : X → ℝ → GasMatrix}



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}

namespace Inputs
variable {A₀ : ℝ≥0} (g : Inputs γ ρ d H u A₀)
    (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (book : X → ℝ → ℝ → CrossingBook (Fin L) κ ν)

variable (hr : Constants γ ρ d C K D V δ a b) (hg : 1 < γ) (hc : IsCutProfile H₀)


private theorem pos_band {v : ℝ} (h : |v-1| < 1/2) :
    v ∈ Icc (1/2:ℝ) (3/2) := by constructor <;> linarith [abs_lt.mp h]

private theorem neg_band {v : ℝ} (h : |v+1| < 1/2) :
    v ∈ Icc (-3/2:ℝ) (-1/2) := by constructor <;> linarith [abs_lt.mp h]

include hr hg hc in
theorem valid (n : ℕ) (v : X) (ht : t ∈ Ico (0:ℝ) H) :
    Slice γ V (baseH γ) δ (g.run H₀ hφ hw Y S τ book n v) t := by
  let F := g.run H₀ hφ hw Y S τ book n v
  let w := meshWidth 0 N
  let Z := initialCenters u v
  have hs := g.small v t
  have hm := g.anchor v t
  have hz : Continuous (fun x => stateMatrix γ (F.U t x)) :=
    (g.profiles H₀ hφ hw Y S τ book hr hg hc n).state.comp'
      (f := fun x : ℝ => (v,t,x)) (by fun_prop)
  obtain ⟨htest,hscale⟩ := hr.controls (F.U t) hz
    (hr.matrix_near hc hφ hw Z Y S t (u v t) hs le_rfl hm)
  have hlabel (e) : |F.m t e| ≤ δ := by
    have hb := sliceMass_bounds (w := w) hc Z S t (u v t) e
    change |sliceMass H₀ w Z S t (u v t) e| ≤ δ
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (hs.trans hr.margin)
  refine ⟨htest,hscale,(g.total H₀ hφ hw Y S τ book n v (Ico_subset_Icc_self ht)).trans hr.size,
    fun l => ⟨hlabel (la l),rfl⟩,fun i => ⟨hlabel (ld i),rfl⟩,
    fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro l
    exact pos_band (hr.left hg hc hφ hw Z Y S (pattern H₀ w Z t) t (u v t) hs hm l)
  · intro i
    exact neg_band (hr.right hg hc hφ hw Z Y S τ t t (u v t) hs hm i)

theorem generator_formula (n : ℕ) (v : X) (t : ℝ) (e : Labels (Fin L) κ ν) :
    (g.run H₀ hφ hw Y S τ book n v).R t e =
      rawR γ (g.run H₀ hφ hw Y S τ book n) H₀ S e (v,t) := by
  rcases e with (l|i)|k <;>
    simp only [run,rawR,sliceField,sliceMass,initialCenters,Sum.elim_inl,Sum.elim_inr,
      aBand_X,aBand_m,dBand_m]

include hr hg hc in
theorem raw (n : ℕ) :
    RawTrial γ H V (baseH γ) δ (g.run H₀ hφ hw Y S τ book n) H₀ S := by
  refine ⟨g.profiles H₀ hφ hw Y S τ book hr hg hc n,
    fun v _ ht => g.valid H₀ hφ hw Y S τ book hr hg hc n v ht,
    fun _ _ _ => le_max_right _ _,g.generator_formula H₀ hφ hw Y S τ book n,
    g.toDomain.measurable hr.toSpeedRange hg hc hφ hw (initialCenters u) Y S τ,
    g.toDomain.velocity hr.toSpeedRange hg hc hφ hw g.centers Y S τ⟩

include hr hg hc in
theorem trial [CompactSpace X] (n : ℕ) :
    TrialData γ H V (baseH γ) δ (g.run H₀ hφ hw Y S τ book n) H₀ S :=
  (g.raw H₀ hφ hw Y S τ book hr hg hc n).trial hg hc hw

end Inputs


end RateMap
end Glass.Reverse12.Weighted

