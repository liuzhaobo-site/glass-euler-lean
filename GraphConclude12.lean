import GraphLower12
import GraphAcoustic12

/-! Simultaneous acoustic and entropy estimates on the same limit trace. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Evolution12.Run.Graph
open New12

variable {γ L H κ A V J : ℝ} {Γ : ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {U : Path}

def Prepared (γ L H J A V B : ℝ) (K : Set (ℝ × ℝ × ℝ)) (Γ : ℝ → ℝ) (κ : ℝ)
    (U : Path) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (δ C M : ℝ) (m : ℕ) (r : Run G ι γ L δ C 2 K m),
    r.total ≤ H ∧ G.Evolves γ δ M B 2 K (reference γ) U ∧ Slope G Γ κ ∧
      r.Initial J A V M

theorem Prepared.shot {B : ℝ} (h : Prepared γ L H J A V B K Γ κ U)
    (hJ : WaveConstant γ J K) : Shot γ H A B K Γ κ U := by
  obtain ⟨G,ι,fi,de,δ,C,M,m,r,hr,he,hs,hi⟩ := h
  exact ⟨G,ι,fi,de,L,δ,C,M,m,r,hr,he,hs,(label_mass r hJ hi).2⟩

theorem graph_estimates (hg : 1 < γ) (hK : IsCompact K) :
    ∃ R D : ℝ, 0 < R ∧ 0 < D ∧ ∀ {L H κ A V J : ℝ} {Γ : ℝ → ℝ} {U : ℕ → Path}
      {f : Profile} {B : ℕ → ℝ},
      0 < L → L ≤ 4 → 0 ≤ H → H ≤ R → 0 < κ → 0 ≤ A → A ≤ 1/2 → 0 ≤ V → V ≤ 1 →
      WaveConstant γ J K →
      Continuous Γ → (∀ x, Γ x ∈ Icc 0 8) →
      (∀ n, Prepared γ L H J A V (B n) K Γ κ (U n)) →
      Integrable f (dx L) → Tendsto (fun n => l1 L (U n 0) f) atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → Tendsto B atTop (𝓝 0) →
      Tendsto (fun n : ℕ × ℕ => ∫ t in Ioo (0:ℝ) 8, l1 L (U n.1 t) (U n.2 t))
        atTop (𝓝 0) →
      ∃ g : Profile, Integrable g (dx L) ∧
        Tendsto (fun n => l1 L (graphTrace Γ (U n)) g) atTop (𝓝 0) ∧
        (∃ a : ℝ → Pair, (fun x => p2 γ (g x) - p2 γ (reference γ)) =ᵐ[dx L] a ∧
          Amount L a (D*A) ∧ ((∀ x, 6 ≤ Γ x) → Amount L a (D*A*V))) ∧
        ∃ d : ℝ → ℝ,
          (fun z => entropy γ (g (L*z)) - entropy γ (f (L*z))) =ᵐ[dx 1] d ∧
          (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |d x|) + eVariationOn d (Ioo 0 1) ≤
            ENNReal.ofReal (16*shockCoeff γ * A^3) := by
  obtain ⟨D,hD,ac⟩ := acoustic hg
  obtain ⟨R,hR,pass⟩ := passage hg hK
  obtain ⟨Q,hQ,amp⟩ := amplitude hg hK
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  refine ⟨min R (ρ/Q),D,by positivity,hD,?_⟩
  intro L H κ A V J Γ U f B hL hX hH hR' hk hA hA' hV hv hJ hm hi hs hf ht hB hB' hc
  have shots (n) := (hs n).shot hJ
  obtain ⟨g,hg',ht',hd⟩ := pass hL hH (le_min_iff.mp hR').1 hk hA' hm hi shots hf ht hB hB' hc
  have hU (n) := (shots n).tracked
  have fin (n) : RangeBound L (reference γ) ρ (graphTrace Γ (U n)) :=
    ⟨(hU n).integrable hm.measurable (fun x _ => hi x),ae_of_all _ (fun x =>
      closedBall_subset_closedBall ((le_div_iff₀' hQ).mp (le_min_iff.mp hR').2)
        (amp (hU n) (Γ x) (hi x) x))⟩
  have hphys : ∀ᵐ x ∂dx L, Physical γ (g x) :=
    (RangeBound.limit fin hg' ht').2.mono fun _ hx => hb hx
  have he (n) :
      let a := fun x => p2 γ (graphTrace Γ (U n) x) - p2 γ (reference γ)
      Amount L a (D*A) ∧ ((∀ x, 6 ≤ Γ x) → Amount L a (D*A*V)) := by
    obtain ⟨_,_,_,_,_,_,_,_,r,_,hu,hΓ,hinit⟩ := hs n
    exact ac r hJ hinit hu hk hΓ hm hi hX hA hV hv
  refine ⟨g,hg',ht',?_,hd⟩
  have hj (n) := (fin n).1
  by_cases hl : ∀ x, 6 ≤ Γ x
  · obtain ⟨a,ha,ha'⟩ := lower_acoustic hg hj hg' hphys ht' (fun n => (he n).2 hl)
    exact ⟨a,ha,le_trans ha' (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (mul_nonneg hD.le hA) hv)),fun _ => ha'⟩
  · obtain ⟨a,ha,ha'⟩ := lower_acoustic hg hj hg' hphys ht' (fun n => (he n).1)
    exact ⟨a,ha,ha',fun hl' => (hl hl').elim⟩

end Glass.Evolution12.Run.Graph

