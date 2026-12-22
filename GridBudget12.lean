import GridCharge12
import BoxWeight12

/-! Estimate the exact grid update at a matching marker configuration
and a fixed reverse state. Matching of the forward strengths has not
been imposed. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology NNReal
namespace Glass.Reverse12.Weighted.RateMap
open Rank Green12 New12.Trains IncidentStrip12 Metric
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {X κ : Type} [TopologicalSpace X] [Fintype κ]
  {H B b c : ℝ} {R : ℝ≥0} {L n k N : ℕ}
  {H₀ φ : ℝ → ℝ} {Z : ℕ → ℝ} {i : ℕ → κ}
  {p : X → ↥(box L κ (Tags ((n+1)*k)) H B R)}
  {u : X → Fin (n+1) → ℝ × ℝ}

omit [TopologicalSpace X] in
theorem meshInput_total (u : X → Fin (n+1) → ℝ × ℝ) (c b : ℝ)
    (hk : 0 < k) (v : X) :
    (∑ r, meshInput k u c b v r) = (∑ l, ‖meanJumps (u v) l‖)/(c*b) := by
  exact (Equiv.sum_comp (finCongr (Nat.mul_assoc 10 (n+1) k).symm)
    (meshWeights k c b (meanJumps (u v)))).trans (mesh_sum hk c b _)

variable {v : X} {q : Fin L → ℝ} {bad : Fin L → Finset (Fin L)} {δ : ℝ}
    {a : TrialBand (Fin L) .a H}

def Charged (N : ℕ) (hN : 0 < N) (Z : ℕ → ℝ) (P : ℝ → ℕ → ℝ)
    (H₀ φ : ℝ → ℝ) (k : ℕ) (a : TrialBand (Fin L) .a H) (σ b E : ℝ) : Prop :=
  ∃ (q : Fin L → ℝ) (bad : Fin L → Finset (Fin L)) (δ : ℝ),
    (∀ l, 0 ≤ q l) ∧ 0 ≤ δ ∧ (∀ l, (bad l).card ≤ N) ∧
    (∑ l, q l) ≤ E*(σ*b^3) ∧ 2*((N:ℝ)^8)^2*N*δ*a.total H ≤ (σ*b^3)^2 ∧
    ∀ r, ∀ t ∈ Icc 0 H, pays hN Z P H₀ φ a (meshWidth 0 k) (meshCenter k r) t q bad δ

theorem box_charge (hcut : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {X κ : Type} [TopologicalSpace X] [Fintype κ]
      {H B b c σ E : ℝ} {R : ℝ≥0} {L n k N : ℕ} {Z : ℕ → ℝ}
      {p : X → ↥(box L κ (Tags ((n+1)*k)) H B R)}
      {u : X → Fin (n+1) → ℝ × ℝ} {a : TrialBand (Fin L) .a H},
      ∀ (hh : 0 ≤ H) (hN : 0 < N), 0 < k → 0 < c → 0 < b →
      Continuous p → Continuous u → ∀ (v : X) (e : Fin L ≃ Fin L) (i : ℕ → κ),
      (∀ t ∈ Icc 0 H, ∀ j, boxMass hh p v t (e j) = a.m j t) →
      (∀ t ∈ Icc 0 H, ∀ j, boxLeft hh p v t (e j) = a.X j t) →
      SharedSpeed a H₀ (meshWidth 0 ((n+1)*k)) →
      Charged N hN Z (boxPrincipal hh i p v) H₀ φ ((n+1)*k) a σ b E →
      (∑ r, meshInput k u c b v r) ≤ (σ*b^3)^2 →
      (∑ r, boxWeights hh hN Z H₀ φ i p u c b v r) ≤ (1+J*(E^2+1))*(σ*b^3)^2 := by
  obtain ⟨J,hJ,grid⟩ := charge_grid hcut hφ
  refine ⟨J,hJ,?_⟩
  intro X κ _ _ H B b c σ E R L n k N Z p u a hh hN hk hc hb hp hu v e i hm hx hshare hpaid hbase
  obtain ⟨q,bad,δ,hq,hd,hbad,hs,hmass,ht⟩ := hpaid
  obtain ⟨_,_,_,hmax⟩ := boxWeights_spec hh hN Z hk hc hb hcut hφ i hp hu
  refine (grid (Z := Z) (P := boxPrincipal hh i p v) (a := a) hN (by positivity)
    (boxWeights hh hN Z H₀ φ i p u c b v) (meshInput k u c b v) hq hd hbad ?_).trans ?_
  · intro r
    obtain ⟨t,h,he,_⟩ := hmax v r
    rw [box_density (φ := φ) Z i _ hh hN hk hcut h hm hx hshare,← mul_assoc] at he
    exact ⟨t,h,he,ht r t h⟩
  have hs' := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hq _) hs 2
  exact (add_le_add hbase (mul_le_mul_of_nonneg_left (add_le_add hs' hmass) hJ.le)).trans_eq
    (by ring)

variable {γ J K A : ℝ}

/-- The five-pass estimate bounds the base allocation before any
assumption on the terminal entropy difference. -/
theorem issued_budget (hg : 1 < γ) (hJ : 1 ≤ J) (hK : 1 ≤ K) (hA : 0 < A) :
    ∃ η D₀ : ℝ, 0 < η ∧ 0 < D₀ ∧
    ∀ {E : Type} [NormedAddCommGroup E] {Y : Set E}
      {n j k : ℕ} {b c G C D σ : ℝ} {f : Profile},
    0 < n → 0 < j → 0 < k → 0 < b → b ≤ c → c ≤ 1/4 → c*b ≤ η →
    0 ≤ C → D₀ ≤ D → C*√c ≤ 1/2 → D*(c*b) ≤ 1 → D^6*c^4 ≤ σ^2 →
    ∀ (run : ∀ x : Coupled n j c b Y, Issued γ b c J G K A j f x.val.1 (places x))
      (x : Coupled n j c b Y), (run x).recorded C →
      (∑ r, meshInput k (fun y => pairs n γ ((run y).P 5)) c b x r) ≤ (σ*b^3)^2 := by
  obtain ⟨η,_,D₀,hη,_,hD₀,h⟩ := issued_fixed hg hJ hK hA
  refine ⟨η,D₀,hη,hD₀,?_⟩
  intro E _ Y n j k b c G C D σ f hn hj hk hb hbc hc he hC hD hs hd hσ run x hrec
  have hc₀ := hb.trans_le hbc
  have ha : ‖x.val.1‖ ≤ √c*b := by simpa only [dist_zero_right] using mem_closedBall.mp x.property.1
  have hf := (h hj hc₀ (by linarith) hb he hD (run x) hrec).1
  rw [meshInput_total _ _ _ hk]
  refine (div_le_iff₀ (by positivity : 0 < c*b)).mpr ?_
  refine (hf.estimates hn hj hg hC (hD₀.le.trans hD) hs hb hbc hc hd ha).1.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hσ (by positivity : 0 ≤ c*b^7)]

end Glass.Reverse12.Weighted.RateMap
