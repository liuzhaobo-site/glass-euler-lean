import JointInput12

/-! The input to the conditional reduction requires a joint family at
each resolution. It contains no complete forward solution, uniform
terminal approximation or matching of terminal entropy differences. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace Glass.Green12
open New12 New12.Trains Stitch12

def Synchronized : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ J K Z R : ℝ, 1 ≤ J ∧ 1 ≤ K ∧ 0 < Z ∧ 0 < R ∧
    ∀ ε D₀ : ℝ, 0 < ε → 0 < D₀ →
    ∃ c r b₀ H B L : ℝ, 0 < c ∧ c ≤ ε ∧ 0 < r ∧ 0 < b₀ ∧ b₀ ≤ c ∧ 0 < H ∧ 0 ≤ B ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ r →
    ∀ f : Profile, Near 1 (reference γ) (r*j*b^3) f →
    ∃ V : ℝ, 0 < V ∧ V ≤ b ∧
    ∃ (m N : ℕ → ℕ) (w e : ℕ → ℝ),
      (∀ i, 0 < m i) ∧ Tendsto m atTop atTop ∧
      Tendsto w atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
      (∀ i, 0 ≤ e i) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ i, ∃ G C D : ℝ, 0 ≤ C ∧ D₀ ≤ D ∧ C*√c ≤ 1/2 ∧ D*(c*b) ≤ 1 ∧
        errorFactor γ C D ≤ R ∧ (2*R)*(3+totalFactor γ C D)*√c < shockCoeff γ / 4 ∧
        HasJointData γ b c J G K Z C D R V H B L (w i) (e i) (m i) j (N i) f

theorem grid_of_synchronized (h : Synchronized) : GridTrials := by
  intro γ hg
  obtain ⟨J,K,Z,R,hJ,hK,hZ,hR,data⟩ := h γ hg
  obtain ⟨ε,M,P,D₀,hε,hM,_,hD₀,go⟩ := joint_piece hg hJ hK hZ hR
  obtain ⟨c,r,b₀,H,B,L,hc,hc',hr,hb₀,hb₁,hH,hB,trial⟩ := data ε D₀ hε hD₀
  let C := max M (max H 48)
  have hMC : M ≤ C := le_max_left _ _
  have hHC : H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 48 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r,C,b₀,H,L,B,hr,hM.trans_le hMC,hb₀,hH,hHC,hB,?_⟩
  intro b hb hb' j hj hjb f hf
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
  refine ⟨lastStart j+12,V,by unfold lastStart; positivity,htime,hV,hVb,F,Y,m,w,e,N,
    ForwardPiece.limit hm hF,hw,hN,he,he',hi,ht,?_,hpos,hm⟩
  intro i
  refine ⟨budget_mono (hF i).budget (mul_le_mul_of_nonneg_right hMC hb.le),
    ?_,(hF i).stop,hstat i,hmatch i⟩
  intro t htime'
  exact ((hF i).entropy t htime').mono fun _ hx => hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hMC (Nat.cast_nonneg j)) (by positivity))

theorem all_of_synchronized (h : Synchronized) :
    TerminationTarget ∧ UniformLocalTarget12 ∧ GlobalTarget :=
  all_from_grid (grid_of_synchronized h)

end Glass.Green12
