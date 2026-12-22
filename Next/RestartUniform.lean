import Next.UniformSection
import Next.StartBoxJet
import Next.ChartBound
import Next.JoinNewLayer
import Next.WedgeEntropy
import Next.CompareBox

open Set
open scoped Topology
namespace Glass.ForwardGrid
open Tilt

theorem restart_uniform {γ b d r J : ℝ} {e : OpenPartialHomeomorph State State}
    {S : ℝ → ℝ} {V : ℝ → State} {B : Set State}
    (hg : 1 < γ) (he : ∀ x, e x = gammaFlux γ b x)
    (hr : ∀ y ∈ e.target, Physical γ (e.symm y) ∧ ContDiffAt ℝ 1 e.symm y)
    (hd : d = 1/chi γ b) (hk : r < d) (hrp : 0 < r) (hJ : 0 < J)
    (hs : ContDiff ℝ 2 S) (hv : ContDiff ℝ 1 V)
    (hB : IsCompact B) (hsub : B ⊆ e.target)
    (h₀ : ∀ x, V x ∈ B ∧ entropy γ (e.symm (V x)) = S x ∧
      1/EulerSound γ (e.symm (V x)) ≤ d-2*(d-r)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ T : ℝ, 4 < T → T < 12 → ∀ Y, evolves γ d r T e.symm V Y →
      (∀ p ∈ wedge T d r, Y p ∈ B ∧ ‖fderiv ℝ Y p‖ ≤ J ∧
        1/EulerSound γ (e.symm (Y p)) ≤ d-2*(d-r)) →
      ∃ Y', evolves γ d r (T+τ) e.symm V Y' ∧ EqOn Y' Y (wedge T d r) := by
  let I : Set ℝ := Icc (-(8/(d-r))) 1
  have hI : IsCompact I := isCompact_Icc
  have hreg := fun y (hy : y ∈ B) => hr y (hsub hy)
  obtain ⟨ℓ,hl,hℓ,w,hwi,hw⟩ := initial_startBox hg hk hs hI hB e.open_source
    (fun y hy => ⟨(hreg y hy).1,(hreg y hy).2,e.map_target (hsub hy)⟩) hv h₀
  have hi (x : ℝ) (hx : x ∈ I) : e (decode γ S (pointArgs w true (0,x))) = V x :=
    decode_trace hg (hsub (h₀ x).1) (hreg _ (h₀ x).1).1 (h₀ x).2.1 (fun i => hwi i x hx)
  let K := chartRange γ d r e.symm S I B
  have hK : ∀ i, IsCompact (K i) := chartRange_compact hg hI hB hs.continuous hreg
  have hP : ∀ i p, p ∈ K i → restartSafe γ d r S e.source i p :=
    chartRange_safe hg hk (fun y hy => ⟨(hreg y hy).1,e.map_target (hsub hy)⟩)
  obtain ⟨D,hD,hcomp⟩ := chart_bound hg hB hreg hJ
  obtain ⟨τ,ht,hu,H⟩ := uniform_section hg hk hs e.open_source hl hI hD hw K hK hP
  refine ⟨τ,ht,?_⟩
  intro T hT hU Y ho hb
  let x₀ := edge T d r
  obtain ⟨hle,hE⟩ := edge_bounds hk hT hU hℓ
  have hlx : -(8/(d-r)) < x₀ := hle.trans (sub_lt_self _ hl)
  have hx : Icc (x₀-ℓ) x₀ ⊆ I := Icc_subset_Icc hle.le hE.le
  have htgt := fun p (hp : p ∈ wedge T d r) => hsub (hb p hp).1
  have hent (p : Plane) (hp : p ∈ wedge T d r) : entropy γ (e.symm (Y p)) = S p.2 := by
    apply Eq.trans _ (h₀ p.2).2.1
    subst d
    exact wedge_entropy hg he hr ho htgt p hp
  have hbase : (0,x₀) ∈ wedge T d r := by
    simpa only [sub_self,mul_zero,x₀] using
      (edge_wedge hk hT (left_mem_Icc.mpr hE.le)).1
  let f := fun i => chartInv γ e.symm i ∘ Y
  have hj := startBox_jet hg hs he hr hd hk (mul_pos (sub_pos.mpr hk) hl)
    (show I ∈ 𝓝 x₀ from Icc_mem_nhds hlx hE) (ho.2 _ hbase) ho.1 hw hi
  have hf : ∀ i, ∀ x ∈ Icc x₀ 1, let p : Plane := ((d-r)*(x-x₀),x)
        ContDiffAt ℝ 1 (f i) p ∧ ‖fderiv ℝ (f i) p‖ ≤ D ∧ pointArgs f i p ∈ K i := by
    intro i x hxx p
    have hp : p ∈ wedge T d r := (edge_wedge hk hT hxx).1
    obtain ⟨hY,hY',hc⟩ := hb p hp
    obtain ⟨hc₁,hc₂⟩ := hcomp Y p (ho.2 _ hp).1 hY hY' i
    have hxi : x ∈ I := ⟨hlx.le.trans hxx.1,hxx.2⟩
    exact ⟨hc₁,hc₂,(x,Y p),⟨⟨⟨hxi,hY⟩,hent p hp⟩,hc⟩,rfl⟩
  obtain ⟨z,hleft,hright,hz⟩ := H x₀ hE.le hx f hf hj
  refine join_new_layer hg he hr hd hk hrp hT hE hl ht hu hs hv ho ?_ hz ?_ ?_
  · intro p hp
    refine ⟨htgt p hp,(hb p hp).2.2.trans_lt ?_⟩
    linarith only [hk]
  · intro x hxx
    have hp := (edge_wedge hk hT hxx).1
    exact decode_trace hg (htgt _ hp) (hr _ (htgt _ hp)).1 (hent _ hp)
      (fun i => hright i _ hxx)
  · exact compare_box hg hs hk hl ht hu hx hw
      (fun p hp hx' => hz p hp ⟨hx'.1,hx'.2.trans hE.le⟩) hleft hi

end Glass.ForwardGrid

