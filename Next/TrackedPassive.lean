import Next.LabelHistory
import Next.RecordedPassive

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass

def FiniteTracking (γ X δ M B S A V : ℝ) (K : Set (ℝ × ℝ × ℝ)) (p : State)
    (F : Path) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (L R : ℕ → Finset ι) (H : MeetingOrder ι G.N L R) (w : ι → ℝ) (C : ℝ),
    G.Evolves γ δ M B S K p F ∧ G.LabelHistory H w γ X C A V

set_option maxHeartbeats 600000 in
theorem tracked_passive {γ J : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hg : 1 < γ) (hK : IsCompact K) (hJ : 1 ≤ J) :
    ∃ C ε D : ℝ, 0 < C ∧ 0 < ε ∧ 0 < D ∧
    ∀ {L H M S : ℝ} {F : ℕ → Path} {δ B : ℕ → ℝ} {f : Profile},
    let p := reference γ
    let V := initialSize p (fun y => f (L*y))
    let A := initialSize (soundPair γ p) (fun y => soundPair γ (f (L*y)))
    0 < L → L ≤ 2 → 0 < H → 0 ≤ S →
    closedBall p (2*(C*H)) ⊆ {u | Physical γ u} →
    Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
    (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
    (∀ n, FiniteTracking γ L (δ n) M (B n) S (J*A) (J*V) K p (F n)) →
    Near L p ε f → Tendsto (fun n => l1 L (F n 0) f) atTop (𝓝 0) →
    ∃ U : Path, Budget L 8 p (2*(C*H)) U ∧ LipBound L 8 (C*H*S) U ∧
      Admissible γ L 8 U ∧ SliceEq L (U 0) f ∧
      let u := fun t y => p2 γ (U t y) - p2 γ p
      ENNReal.ofReal V = eLpNorm (fun y => U 0 y - p) ∞ (dx L) + tv L (U 0) ∧
      ENNReal.ofReal A = eLpNorm (u 0) ∞ (dx L) + tv2 L (u 0) ∧
      (∀ t ∈ Icc (0:ℝ) 8, eLpNorm (u t) ∞ (dx L) + tv2 L (u t) ≤ ENNReal.ofReal (D*A)) ∧
      (∀ t ∈ Icc (0:ℝ) 8, ∃ g : ℝ → ℝ,
        (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx L] g ∧
        (⨆ y ∈ Ioo (0:ℝ) L, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 L) ≤
          ENNReal.ofReal (D*A^3)) ∧
      eLpNorm (u 4) ∞ (dx L) + tv2 L (u 4) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨C,ε,D,hC,hε,hD,hr⟩ := recorded_passive hg hK hJ
  refine ⟨C,ε,D,hC,hε,hD,?_⟩
  intro L H M S F δ B f p V A hL hl hH hS hk hd hb hb' hm ht hf hinit
  have he (n : ℕ) : AnchoredTrial γ L 8 (δ n) M (B n) S K p (F n) ∧
      RecordedTrial γ L (J*A) (J*V) (S/L) (B n) p (F n) := by
    obtain ⟨G,ι,fi,de,l,r,o,w,c,hs,ha⟩ := ht n
    exact ⟨hs.trial L, ha.record hg hL hs⟩
  exact hr hL hl hH hS (div_nonneg hS hL.le) hk hd hb hb' hm
    (fun n => (he n).1) (fun n => (he n).2) hf hinit

end Glass
