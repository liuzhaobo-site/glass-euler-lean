import Completion12
import Decode12
import WindowTrial12
import ShiftTrial12

/-! The L¹ operator has physical Euler representatives on every
translated finite observation interval. No joint measurability of
arbitrary choices of representatives of the L¹ classes is assumed. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12
variable {γ X H T D : ℝ} {K : Set Point} {f : Data}

def EulerWindows (γ X H D : ℝ) (K : Set Point) : Prop :=
  ∀ r, 0 < r → ∀ f, Domain γ X H K r f → ∀ z L : ℝ, 0 < L →
    ∃ U : Path, Admissible γ L r U ∧ Budget L r (reference γ) D U ∧ LipBound L r D U ∧
      ∀ t ∈ Icc (0:ℝ) r, SliceEq L (U t) (decode γ z (op γ X H K t f))

theorem windows (hg : 1 < γ) (hk : IsCompact K) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ H T X : ℝ, 0 < H → H ≤ R → 0 < T →
      MixedGrid12.Later γ H K T → EulerWindows γ X H (C*H) K := by
  obtain ⟨D,hD,go⟩ := anchored_compact hg hk
  have hp : Physical γ (reference γ) := physical_conserved hg
    (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  refine ⟨r/(4*D),4*D,by positivity,by positivity,?_⟩
  intro H T X hH hR hT h s hs f hf z L hL
  obtain ⟨a⟩ := hf.2
  have ha (n : ℕ) := observe_trial (a.actual n) z L
  have hd : Tendsto a.δ atTop (𝓝 0) := squeeze_zero (fun i => (ha i).1)
    (fun i => le_add_of_nonneg_right (ha i).2.1) a.err
  have hb : Tendsto (fun i => min (a.B i) H) atTop (𝓝 0) :=
    squeeze_zero (fun i => le_min (ha i).2.1 hH.le)
      (fun i => (min_le_left _ _).trans (le_add_of_nonneg_left (ha i).1)) a.err
  have hK : closedBall (reference γ) (2*(D*(2*H))) ⊆ {u | Physical γ u} := by
    refine (closedBall_subset_closedBall ?_).trans hball
    linarith only [(le_div_iff₀ (show 0 < 4*D by positivity)).mp hR]
  obtain ⟨U,k,hk',hB,hLip,hA,_,hcv⟩ :=
    go hL hs (show 0 < 2*H by positivity)
      (by norm_num : (0:ℝ) ≤ 2) hK hd hb
      (fun n => show H + min (a.B n) H ≤ 2*H by linarith only [min_le_right (a.B n) H])
      (fun n => shift_trial (ha n).2.2 (a.left n) hs.le (a.right n))
  rw [show 2*(D*(2*H)) = 4*D*H by ring] at hB
  rw [show D*(2*H)*2 = 4*D*H by ring] at hLip
  refine ⟨U,hA,hB,hLip,?_⟩
  intro t ht
  have hi (n : ℕ) : Integrable (fun x => a.U n (a.u n+t) x - reference γ) := a.int ht n
  have hinit : Tendsto (fun n => data γ (a.U n (a.u n+t))) atTop (𝓝 (op γ X H K t f)) :=
    a.tendsto hT h ht
  have h₁ : Tendsto (fun n => l1 L (observe z (a.U (k n)) (a.u (k n)+t)) (U t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hcv ε hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hn t ht
  have h₂ := (decode_lim (L := L) (z := z) hi hinit).comp hk'.tendsto_atTop
  have h₃ (n : ℕ) : Integrable (observe z (a.U (k n)) (a.u (k n)+t)) (dx L) :=
    (decode_int γ z L _).congr (decode_eq (hi (k n)))
  have he := l1_tendsto h₃ h₃ (hB.1 t ht).1 (decode_int γ z L _) h₁ h₂
  exact l1_zero_eq (hB.1 t ht).1 (decode_int γ z L _)
    (tendsto_nhds_unique he (by simp [l1]))

end Glass.Cauchy12
