import Recheck.Clip
import SharpFrame12
import PaperScale12

-- Current TeX 397–448. Reuse the five-pass estimates, not the student's
-- joint assembly. Supply the full parameter family before imposing markers.
noncomputable section
open Set Real Filter MeasureTheory Metric
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12
open Reverse12.Weighted.RateMap Evolution12 MixedGrid12

set_option maxHeartbeats 1600000 in
theorem rebuilt_trials : ScaledTrials := by
  intro γ hg
  have fw : SmallComparison γ := comparison_of_sharp hg (fun _ hk => sharp_frame hg hk)
  obtain ⟨J,G,K,Z,C,s,η₁,hJ,_,hK,hZ,hC,hs,hs',hη₁,issue⟩ := issued_comparison hg fw
  obtain ⟨η₂,D₁,hη₂,_,budget⟩ := issued_budget hg hJ hK hZ
  obtain ⟨β,σ,R₀,L,B,_,_,_,hβ,hσ,hR₀,hL,hB,_,_,_,_,back⟩ :=
    standalone hg (H:=2048) le_rfl
  refine ⟨J,K,Z,hJ,hK,hZ,?_⟩
  intro D₀ _
  let D := max D₀ D₁
  let R := max R₀ (errorFactor γ C D)
  have hR : R₀ ≤ R := le_max_left _ _
  refine ⟨R,hR₀.trans_le hR,?_⟩
  intro ε hε
  obtain ⟨c,b₀,hc,hcε,hcη,hc₄,hb₀,hb₁,hbs,hbβ,hsmall,hσ',_,hcut,amp⟩ :=
    common_scale hg C D R hs hs' (lt_min hη₁ hη₂)
      (lt_min hε (by positivity : 0 < 1/(2*D^6+1))) hβ hσ
  have hscale : D^6*c^4 ≤ (√(c/2))^2 := by
    rw [sq_sqrt (by positivity : 0 ≤ c/2)]
    have hdc : 2*D^6*c ≤ 1 := by
      linarith only [hc,(le_div_iff₀ (by positivity : 0 < 2*D^6+1)).mp
        ((le_min_iff.mp hcε).2)]
    have hl : c^3 ≤ c := pow_le_of_le_one hc.le (by linarith only [hc₄]) (by decide)
    linarith only [hl,mul_le_mul_of_nonneg_right hdc (pow_nonneg hc.le 3)]
  refine ⟨c,s*c,b₀,2048,B,L,hc,(le_min_iff.mp hcε).1,mul_pos hs hc,hb₀,hb₁,by norm_num,hB.le,?_⟩
  intro b hb hb' j hj hj' f hf
  have hbc := hb'.trans hb₁
  have hsc := mul_le_of_le_one_left hc.le hs'
  have hn' : Near 1 (reference γ) (c*j*b^3) f :=
    ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg j))
        (by positivity)))⟩
  obtain ⟨hcb,hd⟩ := amp b hb hb'
  refine ⟨4*b,by positivity,le_rfl,?_⟩
  apply common_sequence (G := G) hC.le D₀ (show D₀ ≤ D from le_max_left _ _) hsmall hd
    (le_max_right R₀ _) hcut
  intro n hn
  filter_upwards [back hn hb (hb'.trans hbβ) hc hσ'.2] with k hback
  obtain ⟨hk,U,hU,hU',A,hA,hconv,hne,rev⟩ := hback
  have hk' : 0 < k := by omega
  let u := fun x : Coupled n j c b A => x.val.1
  have hu : Continuous u := continuous_subtype_val.fst
  have hx : Continuous (places (n := n) (j := j) (c := c) (b := b) (A := A)) :=
    readLocations_continuous.comp (continuous_subtype_val.snd.subtype_mk _)
  have hstrength (x : Coupled n j c b A) : ‖u x‖ ≤ √c*b := by
    simpa only [dist_zero_right] using mem_closedBall.mp x.property.1
  obtain ⟨y,run,hy,hpair,hent,hrec⟩ :=
    issue hc (hcη.trans (min_le_left _ _)) hb (hb'.trans hbs) u places
      hn hj hj' hn' hu hx hstrength
  let raw := fun x => pairs n γ ((run x).P 5)
  have paid (v) (h : y v = places v) : cost (raw v) c b ≤ (√c*b^3)^2 := by
    have h₀ := budget hn hj hk' hb hbc hc₄ (hcb.trans (min_le_right _ _))
      hC.le (show D₁ ≤ D from le_max_right _ _) hsmall hd hscale run v (hrec v h)
    have ha := (arc_total raw v hk' hb hc).trans (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))
    rw [meshInput_total _ _ _ hk'] at ha
    simp only [Function.comp_apply,arc_step] at ha
    exact ha.trans_eq (by rw [mul_pow,mul_pow (√c),sq_sqrt hc.le,sq_sqrt (by positivity : 0 ≤ c/2)]; ring)
  obtain ⟨hco,hcv,hnon⟩ := blocks_geometry n j
  have hball := (matching_ball n (by positivity : 0 < √c*b)).2.2.1
  let _ : CompactSpace (Coupled n j c b A) :=
    isCompact_iff_compactSpace.mp (hball.prod (hco.prod hA))
  obtain ⟨cap,hcap,hbound,hsame⟩ :=
    cap_samples (n:=n) (c:=c) (b:=b) (by positivity : 0 < (√c*b^3)^2)
  obtain ⟨mv,read,hm,hr,_,path⟩ := rev (cap ∘ raw) (hcap.comp hpair) (fun v => hbound (raw v))
  let index (x : Coupled n j c b A) := (x,aux x)
  have hi : Continuous index := continuous_id.prodMk
    (continuous_subtype_val.snd.snd.subtype_mk _)
  let update := mv ∘ index
  refine ⟨hk,(Fin j → (Fin n → ℝ) × (Fin n → ℝ)) × U,inferInstance,inferInstance,
    blocks n j ×ˢ A,⟨⟨hco.prod hA,hcv.prod hconv,hnon.prod hne,readLocations,
    readLocations_continuous,readLocations_surjective hne,combinedMove y update,
    combinedMove_continuous hy (hm.comp hi),read ∘ index,hr.comp hi,run,hpair,hent,
    k,hk',y,marker_eq y update,fun x _ hx => hrec x hx,?_⟩⟩⟩
  intro x hx
  obtain ⟨hyx,hmx⟩ := (combinedMove_fixed y update x).mp hx
  obtain ⟨Y,z,hread,hgrid,_,_⟩ := path x (aux x) hmx
  simp only [Function.comp_apply,hsame _ (paid x hyx)] at hgrid
  obtain ⟨q,v,hinit,ht,he,hz,hanti,hvar,hder⟩ := hgrid
  have gas := gas_samples hg hn he
  refine ⟨Y,hinit,ht,gas.1,hread.trans gas.2.symm,z,hread,hz,hanti,
    hvar.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hR (by positivity))),?_⟩
  intro i t ht' ho
  refine le_trans ?_ (hder i t ht' ho)
  refine div_le_div_of_nonneg_right ?_ (mesh_width_pos n hk').le
  rw [arc_weight,meshWeights,meshWeight]
  refine Finset.sum_le_sum fun l _ => ?_
  split
  · exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (pairLength_bounds _).1 (by positivity)) (by positivity)
  exact le_rfl

-- TeX 245–263, 477–482. Same three targets, no Submission12 import.
theorem rebuilt_main : TerminationTarget ∧ UniformLocalTarget12 ∧ GlobalTarget := by
  have g := grid_of_scaled_trials rebuilt_trials
  have t := termination_from_unit (unit_of_matched (trials_matched (trials_of_grid g)))
  exact ⟨t,local_of_termination12 t constant_control,global_from_termination t⟩

end Glass.Green12
