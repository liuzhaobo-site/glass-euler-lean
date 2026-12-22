import Paper.Sections.SpatialColumn
import Paper.Sections.MeshPlan

/-! §9.3. Stationary generators and positions are fixed on the whole
time interval. Only the label mass contributes to the evolution. -/
open Set Filter
open scoped Classical Matrix.Norms.Operator Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H t w : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
  {F : MeshRun (Fin L) κ ν N n H} {p : State} {c : ν → ℝ}
  {J : Finset (Fin L)} {O : Finset κ} {φ : ℝ → ℝ}

theorem fixed_evolution (ht : t ∈ Ioo 0 H)
    (hm : ∀ i, HasDerivAt (F.k.m i) (spaceRate F.P (lk i) t) t)
    (hb : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hp : MeshPlan F.a F.d F.k F.P c J O φ w)
    (H₀ : ℝ → ℝ) (S : Finset κ) (x : ℝ) :
    let A := fun s => mixR (F.k.labelDensity s x) (fun i => F.R s (lk i))
    let B := fun y => mixPhi (F.k.labelDensity t y) (fun i => F.v t (lk i))
      (fun i => F.R t (lk i))
    DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ B x ∧
      deriv A t + deriv B x =
        ∑ i, spaceRate F.P (lk i) t • baseDensity γ F H₀ S t (lk i) x := by
  intro A B
  have ht' := Ioo_subset_Icc_self ht
  have hd (i : ν) : HasDerivAt (fun s => F.k.labelDensity s x i • F.R s (lk i))
      (spaceRate F.P (lk i) t • baseDensity γ F H₀ S t (lk i) x) t := by
    change HasDerivAt _ (spaceRate F.P (lk i) t •
      (F.k.φ i (x-F.k.X i t) • gasGenerator γ 0 (-1) 0)) t
    rw [(hp.stationary i).2.2 t ht',smul_smul]
    refine (((hm i).mul_const (F.k.φ i (x-c i))).smul_const
      (gasGenerator γ 0 (-1) 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simp only [TrialBand.labelDensity,(hp.stationary i).2.2 s hs,(hb.fixed s hs i).1]
  have hA : HasDerivAt A (∑ i, spaceRate F.P (lk i) t • baseDensity γ F H₀ S t (lk i) x) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i
  have he : B = fun _ => 0 := by
    funext y
    simp [B,mixPhi,fun i => (hb.fixed t ht' i).2]
  have hB : HasDerivAt B 0 x := he.symm ▸ hasDerivAt_const x (0 : GasMatrix)
  exact ⟨hA.differentiableAt,hB.differentiableAt,by rw [hA.deriv,hB.deriv,add_zero]⟩

end Glass
