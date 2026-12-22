import Paper.Sections.KinematicRuns
import Paper.Sections.StrongPair

/-! §9.3, (9.5). Joint compatibility and distributional estimate
for the reverse equation with the actual initial total strength. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

theorem strong_fixed (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ K : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < K ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ n : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))},
      F.Valid γ (reference γ) c b → F.Seeded J z tag → F.update J c b = z →
      Kinematics γ H₀ φ J tag W F →
      let E := compatError (trialZ γ F.U) (runPhi F)
      IntegrableOn (Function.uncurry E) (strip 1 H) ∧
      ∀ j : Fin 3, ∀ ψ : Test, UnitTest 1 H ψ →
        (∫ z in strip 1 H, ‖E z.1 z.2‖) +
          |weak 1 H F.U (fun u => u j) (fun u => -(flux γ u j)) ψ| ≤
          K * bandsMass F.a F.d F.k 0 * trialError c b n N := by
  have hH' : 0 ≤ H := by linarith
  obtain ⟨ε,c₁,A,hε,hc₁,hA,hr⟩ := compatibility_budget hg hH hc hφ
  obtain ⟨δ,D,hδ,hD,hd⟩ := transport_budget hg hH' hc
  obtain ⟨α,C,hα,hC,ha⟩ := strong_pair hg hH'
  obtain ⟨η,hη,hb⟩ := balance_smooth hg hH'
  refine ⟨min (min ε δ) (min α η),min c₁ 1,(1+C)*A+D,by positivity,by positivity,
    by positivity,?_⟩
  intro b h c hc' n
  obtain ⟨hed,hah⟩ := le_min_iff.mp h.2
  obtain ⟨he',hd'⟩ := le_min_iff.mp hed
  obtain ⟨ha',hh⟩ := le_min_iff.mp hah
  obtain ⟨hc₁',hc₂⟩ := le_min_iff.mp hc'.2
  have hsmall : c ∈ Ioc (0:ℝ) 1 := ⟨hc'.1,hc₂⟩
  filter_upwards [eventually_gt_atTop 0,hr b ⟨h.1,he'⟩ c ⟨hc'.1,hc₁'⟩ n] with N hN hs
  intro κ ν _ _ L J tag F W z hv hseed hfix hkin E
  obtain ⟨r,i,y,O,S,w,hm,hrow,hw,hsh,hp,ho,hvel,hgen,hgap,hflow,hwm,hl,he⟩ := hkin
  let u : Fin (10*N) := ⟨0,by omega⟩
  let _ : Nonempty (↥S) := ⟨⟨i 0 u,hm.table.principal 0 u⟩⟩
  have hplan := hm.mesh.plan (F.fixed z hseed.initial hfix).1
  obtain ⟨h₁,h₂,h₃⟩ := hb b ⟨h.1,hh⟩ c hsmall hv hplan
  have hmix := MeshGenerators.local_mix hg hc hv.motion hgen h₁ h₂ h₃
  have hsign := fun t ht =>
    And.intro (fun l => le_trans (by norm_num : (0:ℝ) ≤ 1/2) ((hvel t ht).1 l).1) (hvel t ht).2
  obtain ⟨hi,hE⟩ := hs hv hm hseed hw hsh hp hrow hfix ho hvel hgen hgap hflow
  refine ⟨hi,?_⟩
  intro j ψ hψ
  have hweak := ha b ⟨h.1,ha'⟩ c hsmall hv ho hsign hmix j ψ hψ
  have htr := hd b ⟨h.1,hd'⟩ c hsmall hv hm hseed hfix ho hsign hsh hgap hgen hp hflow hwm
    hl he j ψ hψ
  have ht := left_mem_Icc.mpr hH'
  have hV : 0 ≤ bandsMass F.a F.d F.k 0 := add_nonneg
    (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht)) (F.k.nonneg_total ht)
  have he' : √(meshWidth 0 N) ≤ trialError c b n N := le_add_of_nonneg_right (sq_nonneg _)
  refine (add_le_add hE (hweak.trans (add_le_add (mul_le_mul_of_nonneg_left hE hC.le)
    (htr.trans (mul_le_mul_of_nonneg_left he' (mul_nonneg hD.le hV)))))).trans_eq ?_
  ring

end Glass
