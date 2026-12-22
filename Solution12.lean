import Bounds12
import Record12
open Set Metric MeasureTheory Filter
open scoped Topology
namespace Glass.New12


def FiniteTracking (γ X δ M B S A V : ℝ) (K : Set (ℝ × ℝ × ℝ)) (p : State)
    (F : Path) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (L R : ℕ → Finset ι) (H : MeetingOrder ι G.N L R) (w : ι → ℝ) (C : ℝ),
    G.Evolves γ δ M B S K p F ∧ G.LabelHistory12 H w γ X C A V


theorem train_solution {γ J R : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hg : 1 < γ) (hk : IsCompact K) (hj : 1 ≤ J) (hr : 0 < R) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
    ∀ {n : ℕ} {c b M S : ℝ} {δ B : ℕ → ℝ} {f : Profile} {F : ℕ → Path}
      (h : TrainData n c b),
    let p := reference γ
    let g := fun x => train γ b h.w h.z f (x-3)
    let V := initialSize p (fun y => g (4*y))
    let A := initialSize (soundPair γ p) (fun y => soundPair γ (g (4*y)))
    0 < b → b ≤ η → c ≤ 1 → Near 1 p b f → 0 ≤ S →
    Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) → (∀ k, 0 ≤ B k) →
    (∀ k, M + B k ≤ R*b) →
    (∀ k, FiniteTracking γ 4 (δ k) M (B k) S (J*A) (J*V) K p (F k)) →
    Tendsto (fun k => l1 4 (F k 0) g) atTop (𝓝 0) →
    ∃ U : Path, Admissible γ 4 8 U ∧ TimeLip 4 8 U ∧ SliceEq 4 (U 0) g ∧
      TrialBounds γ b C f U := by
  obtain ⟨D,hD,H⟩ := recorded_compact hg hk
  let Z := 2*D*R
  have hZ : 0 < Z := by unfold Z; positivity
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr',hphys⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨η,C,hη,hle,hC,hbound⟩ := train_bounds hg hj hZ
  refine ⟨min η (r/Z),C,by positivity,(min_le_left _ _).trans hle,hC,?_⟩
  intro n c b M S δ B f F h p g V A hb hb' hc hf hS hd hB hB' hm ht hinit
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  have he (k : ℕ) : AnchoredTrial γ 4 8 (δ k) M (B k) S K p (F k) ∧
      RecordedTrial γ 4 (J*A) (J*V) (S/4) (B k) p (F k) := by
    obtain ⟨G,ι,fi,de,l,r',o,w,c',hs,ha⟩ := ht k
    exact ⟨hs.trial 4, ha.record hg (by norm_num) hs⟩
  have eq : 2*(D*(R*b)) = Z*b := by unfold Z; ring
  have hsub : closedBall p (2*(D*(R*b))) ⊆ {u | Physical γ u} := by
    rw [eq]
    exact (closedBall_subset_closedBall ((le_div_iff₀' hZ).mp hb₂)).trans hphys
  obtain ⟨_,_,hnear⟩ := train_near hg
  have hi : Integrable g (dx 4) := (hnear h hb.le (hb₁.trans hle) hc hf).1
  obtain ⟨U,hu,hl,had,h₀,htr⟩ := H (by norm_num : (0:ℝ) < 4) (mul_pos hr hb)
    hS (show 0 ≤ S/4 by positivity) hsub hd hB hB' hm
    (fun k => (he k).1) (fun k => (he k).2) hi hinit
  rw [eq] at hu
  exact ⟨U,had,⟨fun t ht => (hu.1 t ht).1, D*(R*b)*S, by positivity,hl⟩,h₀,
    hbound h hb hb₁ hc hf h₀ hu htr⟩

end Glass.New12
