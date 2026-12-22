import FromInput12

/-! Synchronized trial families can be varied with the refinement index.
The forward path, the final trace and the matching parameter are selected
only after applying the joint fixed point theorem. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains IncidentStrip12 Stitch12

variable {γ b c J G K Z C D R V H B L w e : ℝ} {n j N : ℕ} {f : Profile}

/-- Data on the full product before fixing anything. The ambient space
and auxiliary domain may change with the mesh. In particular, locations
of all 2j launches are read off the input parameter, not selected by
pointwise applications of the fixed point theorem. -/
structure JointData (γ b c J G K Z C D R V H B L w e : ℝ) (n j N : ℕ) (f : Profile)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) where
  compact : IsCompact A
  convex : Convex ℝ A
  nonempty : A.Nonempty
  loc : A → Locations j n
  loc_cont : Continuous loc
  loc_all : Function.Surjective loc
  move : trialDomain n (√c*b) A → A
  move_cont : Continuous move
  star : trialDomain n (√c*b) A → CellMeans n
  star_cont : Continuous star
  run : ∀ x : trialDomain n (√c*b) A, Issued γ b c J G K Z j f x.val.1 (loc ⟨x.val.2,x.property.2⟩)
  pair_cont : Continuous (fun x => pairs n γ ((run x).P 5))
  ent_cont : Continuous (fun x => IncidentStrip12.ent n γ ((run x).P 5))
  k : ℕ
  kpos : 0 < k
  marker : trialDomain n (√c*b) A → Locations j n
  update : ∀ x, marker x = loc (move x)
  record : ∀ x, move x = (⟨x.val.2,x.property.2⟩ : A) →
    marker x = loc ⟨x.val.2,x.property.2⟩ → (run x).recorded C
  reverse : ∀ x, move x = (⟨x.val.2,x.property.2⟩ : A) →
    ∃ Y : Path, SliceEq 1 (Y 0) (const (reference γ)) ∧
      TransportTrial γ H V L (B*V) (reverseError w N e) (reference γ) Y ∧
      StationaryTrace γ (Y H) ∧ star x = midSamples n (entropy γ ∘ Y H) ∧
      ∃ z : ℝ → ℝ, star x = midSamples n z ∧ Differentiable ℝ z ∧ Antitone z ∧
        eVariationOn z univ ≤ ENNReal.ofReal (R*b^6) ∧
        ∀ i : Fin (10*(n+1)*k), ∀ y ∈ meshCell n k i.val, y ∈ Set.Ioo 0 1 →
          meshWeights k c b (meanJumps (pairs n γ ((run x).P 5))) i / meshWidth n k ≤ -deriv z y

def HasJointData (γ b c J G K Z C D R V H B L w e : ℝ) (n j N : ℕ) (f : Profile) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (A : Set E),
    Nonempty (JointData γ b c J G K Z C D R V H B L w e n j N f E A)

set_option maxHeartbeats 650000 in
theorem joint_piece (hg : 1 < γ) (hJ : 1 ≤ J) (hK : 1 ≤ K) (hZ : 0 < Z) (hR : 0 < R) :
    ∃ ε M P D₀ : ℝ, 0 < ε ∧ 0 < M ∧ 0 < P ∧ 0 < D₀ ∧
    ∀ b : ℝ, 0 < b → ∃ T : ℝ,
    ∀ {n j N : ℕ} {c G C D V H B L w e : ℝ} {f : Profile},
      0 < n → 0 < j → b ≤ c → c ≤ ε → 0 ≤ C → D₀ ≤ D → C*√c ≤ 1/2 → D*(c*b) ≤ 1 →
      errorFactor γ C D ≤ R → (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 →
      HasJointData γ b c J G K Z C D R V H B L w e n j N f →
      ∃ (F Y : Path) (u : Profile), ForwardPiece γ b (lastStart j+12) M T P n j f u F ∧
        SliceEq 1 (Y 0) (const (reference γ)) ∧
        TransportTrial γ H V L (B*V) (reverseError w N e) (reference γ) Y ∧
        StationaryTrace γ (Y H) ∧
        adjacent (midSamples n (entropy γ ∘ Y H)) =
          adjacent (midSamples n (entropy γ ∘ F (lastStart j+12))) := by
  obtain ⟨δ,O,D₀,hδ,hO,hD₀,derive⟩ := issued_fixed hg hJ hK hZ
  obtain ⟨ε,M,P,hε,hM,hP,go⟩ := match_piece hg (show 0 < Z+1 by positivity) hO hR
  refine ⟨min ε (min 1 δ),M,P,D₀,by positivity,hM,hP,hD₀,?_⟩
  intro b hb
  obtain ⟨T,choosePath⟩ := go b hb
  refine ⟨T,?_⟩
  intro n j N c G C D V H B L w e f hn hj hbc hc hC hD hs hd hr hcut data
  obtain ⟨E,hE,hE',A,⟨p⟩⟩ := data
  simp only [le_min_iff] at hc
  have hc₀ := hb.trans_le hbc
  have hcb := (mul_le_of_le_one_right hc₀.le (hbc.trans hc.2.1)).trans hc.2.2
  obtain ⟨x,hx,_,F,hF,hmatch⟩ :=
    choosePath (f := f) p.compact p.convex p.nonempty hn p.kpos hj hbc hc.1 hC
      (hD₀.le.trans hD) hs hd hr hcut (fun x => (p.run x).P 5) p.star p.move p.pair_cont
      p.ent_cont p.star_cont p.move_cont
      (fun x hx => derive hj hc₀ hc.2.1 hb hcb hD (p.run x) (p.record x hx ((p.update x).trans (congrArg p.loc hx))))
      (fun x hx => by obtain ⟨_,_,_,_,_,hz⟩ := p.reverse x hx; exact hz)
  obtain ⟨Y,hinit,hy,hstat,he,_⟩ := p.reverse x hx
  exact ⟨F,Y,_,hF,hinit,hy,hstat,by rw [← he]; exact hmatch⟩

end Glass.Green12
