import ForwardPiece12

/-! A full forward piece from a matched incident family. The hypotheses
on continuity of the averages, the moving parameters, and the two
estimates at fixed parameters are explicit. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains FinishStrip12 IncidentStrip12 Stitch12
variable {γ b a c R Z H : ℝ} {n j : ℕ} {U : Path} {w f : Profile}

structure IncidentPiece (γ b c a Z H : ℝ) (j : ℕ) (f w : Profile) (U : Path) : Prop where
  start : SliceEq 1 (U 0) f
  sol : Admissible γ 1 (a+8) U
  budget : Budget 1 (a+8) (reference γ) (Z*b) U
  entropy : EntropyBudget γ 1 (a+8) (reference γ) (H*j*b^3) U
  small : Near 1 (reference γ) (c*b) w
  ent : Ent γ (H*j*b^3) w
  captured : Captured γ b a U w

theorem incident_exists (hg : 1 < γ) :
    ∃ s η Z H : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < η ∧ 0 < Z ∧ 0 < H ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} {a : Strengths n}
      {x y : Fin j → Fin n → ℝ},
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ‖a‖ ≤ √c*b → (∀ i, Monotone (x i)) → (∀ i, Monotone (y i)) →
      (∀ i k, x i k ∈ Icc (0:ℝ) (1/2)) → (∀ i k, y i k ∈ Icc (0:ℝ) (1/2)) →
      ∃ (U : Path) (w : Profile), IncidentPiece γ b c (lastStart j) Z H j f w U := by
  obtain ⟨J,G,K,Z,s,η,E,H,_,_,_,hZ,hs,hs',hη,_,hH,go⟩ := traced_stitch hg
  refine ⟨s,η,Z+1,H,hs,hs',hη,by positivity,hH,?_⟩
  intro n j b c f a x y hn hj hc hc' hb hb' hj' hf ha hx hy hx' hy'
  obtain ⟨_,_,_,_,_,_,_,P,_,U,_,_,_,hY,hU,htr,_,hB,hent,he,_⟩ :=
    go hn hj hc hc' hb hb' hj' hf ha hx hy hx' hy'
  exact ⟨U,P 5,hU.piece.start,hU.piece.admissible,hB,hent,hY.final,he,htr⟩

theorem grid_piece (hg : 1 < γ) (hZ : 0 < Z) (hH : 0 < H) (hR : 0 < R) :
    ∃ ε M L : ℝ, 0 < ε ∧ 0 < M ∧ 0 < L ∧
    ∀ b : ℝ, 0 < b → ∃ K : ℝ,
    ∀ {n j : ℕ} {U : Path} {a c : ℝ} {w f : Profile},
    0 < n → 0 < j → 0 ≤ a → b ≤ c → 0 < c → c ≤ ε →
    IncidentPiece γ b c a Z H j f w U → Grid γ b c R n w →
    ∃ W, ForwardPiece γ b (a+12) M K L n j f w W := by
  obtain ⟨δ,C,L,hδ,hC,hL,go⟩ := attach hg hR
  obtain ⟨η,M,hη,hM,bnd⟩ := end_bounds hg hZ hH hC
  refine ⟨min δ η,M,L,lt_min hδ hη,hM,hL,?_⟩
  intro b hb
  obtain ⟨K,hK⟩ := bnd b hb
  refine ⟨K,?_⟩
  intro n j U a c w f hn hj ha hbc hc hc' hi h
  obtain ⟨q,v,hq⟩ := go hn ha hb hbc hc (hc'.trans (min_le_left _ _)) hi.sol hi.captured hi.small h
  exact ⟨_,hK hn hj ha hbc hc (hc'.trans (min_le_right _ _))
    hi.start hi.sol hi.budget hi.entropy hi.small hi.ent h hq⟩




set_option maxHeartbeats 650000 in
theorem match_piece (hg : 1 < γ) (hZ : 0 < Z) (hH : 0 < H) (hR : 0 < R) :
    ∃ ε M L : ℝ, 0 < ε ∧ 0 < M ∧ 0 < L ∧
    ∀ b : ℝ, 0 < b → ∃ A : ℝ,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k j : ℕ} {c C D : ℝ} {f : Profile} {K : Set E},
    IsCompact K → Convex ℝ K → K.Nonempty →
    0 < n → 0 < k → 0 < j → b ≤ c → c ≤ ε →
    0 ≤ C → 0 ≤ D → C*√c ≤ 1/2 → D*(c*b) ≤ 1 →
    errorFactor γ C D ≤ R → (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 →
    ∀ (W : trialDomain n (√c*b) K → Profile)
      (star : trialDomain n (√c*b) K → CellMeans n)
      (move : trialDomain n (√c*b) K → K),
      Continuous (fun x => pairs n γ (W x)) → Continuous (fun x => IncidentStrip12.ent n γ (W x)) →
      Continuous star → Continuous move →
      (∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
        Forward γ C D c b j x.val.1 (pairs n γ (W x)) (IncidentStrip12.ent n γ (W x)) ∧
        ∃ U, IncidentPiece γ b c (lastStart j) Z H j f (W x) U) →
      (∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
        ∃ z : ℝ → ℝ, star x = midSamples n z ∧ Differentiable ℝ z ∧ Antitone z ∧
          eVariationOn z univ ≤ ENNReal.ofReal (R*b^6) ∧
          ∀ i : Fin (10*(n+1)*k), ∀ y ∈ meshCell n k i.val, y ∈ Set.Ioo 0 1 →
            meshWeights k c b (meanJumps (pairs n γ (W x))) i / meshWidth n k ≤ -deriv z y) →
      ∃ x, move x = (⟨x.val.2,x.property.2⟩ : K) ∧
        (∑ i, ‖meanJumps (pairs n γ (W x)) i‖) ≤ D^6*c^5*b^7 ∧
        ∃ F, ForwardPiece γ b (lastStart j+12) M A L n j f (W x) F ∧
          adjacent (star x) = adjacent (midSamples n (entropy γ ∘ F (lastStart j+12))) := by
  obtain ⟨ε,M,L,hε,hM,hL,go⟩ := grid_piece hg hZ hH hR
  obtain ⟨δ,hδ,hsm⟩ := small hg
  refine ⟨min ε (min δ (1/4)),M,L,by positivity,hM,hL,?_⟩
  intro b hb
  obtain ⟨A,hA⟩ := go b hb
  refine ⟨A,?_⟩
  intro E _ _ n k j c C D f K hK hv hne hn hk hj hbc hc hC hD hs hd hR' hcut W star move
    hu hst hstar hm hf hr
  obtain ⟨hcε,hcδ,hc'⟩ : c ≤ ε ∧ c ≤ δ ∧ c ≤ 1/4 := by simpa only [le_min_iff] using hc
  have hc₀ := hb.trans_le hbc
  have hsp (x) (hx : move x = (⟨x.val.2,x.property.2⟩ : K)) :=
    (hsm (n := n) hn hb (by linarith only [hbc,hc']) hc₀ hcδ
      (Classical.choose_spec (hf x hx).2).small).speed
  obtain ⟨x,hx,hvar,z,hz,hadj,_,htv,hmatch⟩ :=
    match_series hK hv hne hn hk hj hg hb hbc hc' hC hD hs hd hR' hcut
      (fun x => pairs n γ (W x)) (fun x => IncidentStrip12.ent n γ (W x)) star move hu hst hstar hm
      (fun y hy => ⟨(hf y hy).1,hsp y hy⟩) hr
  have he : z = strength n γ b (W x) := by
    funext i
    obtain ⟨a,_,_,_,_,hunique⟩ := incident_strength hg hb (hsp x hx i)
    exact (hunique _ (hz i).2.1).trans (hunique _ (drive_spec hg hb (hsp x hx i)).2.1).symm
  subst z
  obtain ⟨U,hU⟩ := (hf x hx).2
  obtain ⟨F,hF⟩ := hA hn hj (by unfold lastStart; positivity) hbc hc₀ hcε hU ⟨htv,hmatch⟩
  exact ⟨x,hx,hvar,F,hF,by rw [hF.samples]; exact hadj⟩

end Glass.Green12
