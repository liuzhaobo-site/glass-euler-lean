import Sync12
import Paper.Sections.LegTrans

/-! The lower bound on D comes from the forward evolution. Only after
selecting it can one budget the output bound R. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Stitch12 IncidentStrip12

/-- The earlier order cannot support a nonempty sequence. Even the
constant datum with a single pair would force R+1 ≤ R. -/
theorem not_synchronized : ¬ Synchronized := by
  intro h
  have hg : (1:ℝ) < 2 := by norm_num
  obtain ⟨_,_,_,R,_,_,_,hR,chooseData⟩ := h 2 hg
  obtain ⟨c,r,b₀,H,B,L,_,_,hr,hb₀,_,_,_,tr⟩ :=
    chooseData 1 (R+1) one_pos (by positivity)
  let b := min b₀ (min 1 r)
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hbr : b ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hj : (↑(1:ℕ) : ℝ)*b^2 ≤ r := by
    rw [Nat.cast_one,one_mul,pow_two]
    exact (mul_le_of_le_one_right hb.le hb₁).trans hbr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,go⟩ :=
    tr b hb (min_le_left _ _) 1 le_rfl hj (const (reference 2)) (near_const (by positivity) _)
  obtain ⟨_,C,D,_,hD,_,_,hR',_⟩ := go 0
  have hq : D + 5*D^4 + 32*shockCoeff 2 ≤ R := (le_max_right _ _).trans hR'
  linarith only [hD,hq,shockCoeff_pos hg,show 0 ≤ D^4 by positivity]

variable {γ J K Z : ℝ}

set_option maxHeartbeats 650000 in
theorem joint_piece_scaled (hg : 1 < γ) (hJ : 1 ≤ J) (hK : 1 ≤ K) (hZ : 0 < Z) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ R : ℝ, 0 < R →
    ∃ ε M P : ℝ, 0 < ε ∧ 0 < M ∧ 0 < P ∧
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
  refine ⟨D₀,hD₀,?_⟩
  intro R hR
  obtain ⟨ε,M,P,hε,hM,hP,go⟩ := match_piece hg (show 0 < Z+1 by positivity) hO hR
  refine ⟨min ε (min 1 δ),M,P,by positivity,hM,hP,?_⟩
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

def ScaledTrials : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ J K Z : ℝ, 1 ≤ J ∧ 1 ≤ K ∧ 0 < Z ∧
    ∀ D₀ : ℝ, 0 < D₀ → ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε →
    ∃ c r b₀ H B L : ℝ, 0 < c ∧ c ≤ ε ∧ 0 < r ∧ 0 < b₀ ∧ b₀ ≤ c ∧ 0 < H ∧ 0 ≤ B ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ r →
    ∀ f : Profile, Near 1 (reference γ) (r*j*b^3) f →
    ∃ V : ℝ, 0 < V ∧ V ≤ 4*b ∧
    ∃ (m N : ℕ → ℕ) (w e : ℕ → ℝ),
      (∀ i, 0 < m i) ∧ Tendsto m atTop atTop ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
      (∀ i, 0 ≤ e i) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ i, ∃ G C D : ℝ, 0 ≤ C ∧ D₀ ≤ D ∧ C*√c ≤ 1/2 ∧ D*(c*b) ≤ 1 ∧
        errorFactor γ C D ≤ R ∧ (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 ∧
        HasJointData γ b c J G K Z C D R V H B L (w i) (e i) (m i) j (N i) f

theorem grid_of_scaled_trials (h : ScaledTrials) : GridTrials := by
  intro γ hg
  obtain ⟨J,K,Z,hJ,hK,hZ,base⟩ := h γ hg
  obtain ⟨D₀,hD₀,uniform⟩ := joint_piece_scaled hg hJ hK hZ
  obtain ⟨R,hR,data⟩ := base D₀ hD₀
  obtain ⟨ε,M,P,hε,hM,_,go⟩ := uniform R hR
  obtain ⟨c,r,b₀,H,B,L,hc,hc',hr,hb₀,hb₁,hH,hB,trial⟩ := data ε hε
  let C := max M (max H 48)
  have hMC : M ≤ C := le_max_left _ _
  have hHC : H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 48 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r/64,C,b₀,H,L,B,by positivity,hM.trans_le hMC,hb₀,hH,hHC,hB,?_⟩
  intro d hd hd' j hj hjd f hfd
  let b := d/4
  have hb : 0 < b := by unfold b; positivity
  have hbd : b ≤ d := by unfold b; linarith
  have hb' := hbd.trans hd'
  have hjb : (j:ℝ)*b^2 ≤ r := by
    unfold b
    linarith only [hjd,hr]
  have hf : Near 1 (reference γ) (r*j*b^3) f := by
    rw [show r*(j:ℝ)*b^3 = r/64*j*d^3 by unfold b; ring]
    exact hfd
  obtain ⟨V,hV,hVb,m,N,w,e,hpos,hm,hw,hN,he,he',solve⟩ := trial b hb hb' j hj hjb f hf
  obtain ⟨T,takeOne⟩ := go b hb
  have hall (i : ℕ) :
      ∃ (F Y : Path) (u : Profile), ForwardPiece γ b (lastStart j+12) M T P (m i) j f u F ∧
        SliceEq 1 (Y 0) (const (reference γ)) ∧
        TransportTrial γ H V L (B*V) (reverseError (w i) (N i) (e i)) (reference γ) Y ∧
        StationaryTrace γ (Y H) ∧
        adjacent (midSamples (m i) (entropy γ ∘ Y H)) =
          adjacent (midSamples (m i) (entropy γ ∘ F (lastStart j+12))) := by
    obtain ⟨G,A,D,hA,hD,hs,hd,hr',hcut,hdata⟩ := solve i
    exact takeOne (hpos i) hj (hb'.trans hb₁) hc' hA hD hs hd hr' hcut hdata
  choose F Y u hF hi ht hstat hmatch using hall
  have htime : lastStart j+12 ≤ C*j := by
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact le_trans (show lastStart j+12 ≤ 48*j by unfold lastStart; linarith)
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg j))
  refine ⟨lastStart j+12,V,by unfold lastStart; positivity,htime,hV,hVb.trans (by unfold b; linarith),F,Y,m,w,e,N,
    ForwardPiece.limit hm hF,hw,hN,he,he',hi,ht,?_,hpos,hm⟩
  intro i
  refine ⟨budget_mono (hF i).budget (mul_le_mul hMC hbd hb.le (hM.le.trans hMC)),
    ?_,(hF i).stop,hstat i,hmatch i⟩
  intro t htime'
  exact ((hF i).entropy t htime').mono fun _ hx => hx.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hMC (Nat.cast_nonneg j)) (pow_le_pow_left₀ hb.le hbd 3)
    (by positivity) (mul_nonneg (hM.le.trans hMC) (Nat.cast_nonneg j)))

theorem all_of_scaled_trials (h : ScaledTrials) :
    TerminationTarget ∧ UniformLocalTarget12 ∧ GlobalTarget :=
  all_from_grid (grid_of_scaled_trials h)

end Glass.Green12
