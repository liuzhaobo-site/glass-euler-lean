import Play12
import TracedStitch12

/-! Glue the marked launches themselves to the five traced transfers.
No second choice of offsets or paths occurs at concatenation. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12
variable {γ Z : ℝ}

theorem marked_stitch (hg : 1 < γ) (hZ : 0 < Z) :
    ∃ J G K s η E H : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < s ∧ s ≤ 1 ∧
    0 < η ∧ 0 < E ∧ 0 < H ∧
    ∀ {n j : ℕ} {C b c : ℝ} {f : Profile} (a : Strengths n),
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ‖a‖ ≤ √c*b → MarkedLaunch γ Z C c b n →
      ∃ (L R : Fin j → TrainData n c b), ∃ F M X W, ∃ (P : ℕ → Profile) (Y : ℕ → Path) (U : Path),
        F 0 = f ∧ (∀ i, (L i).w = left a) ∧ (∀ i, (R i).w = right a) ∧
        Relay12.Run γ K Z (c*b/G^5) L R F M X W ∧ Recorded γ C L R F M X W ∧
        P 0 = F j ∧ Restarted γ J c b P Y ∧ Joined γ b Z c f P X W Y U ∧
        Captured γ b (lastStart j) U (P 5) ∧
        lastStart j + 8 ≤ 44*j ∧
        Budget 1 (lastStart j+8) (reference γ) ((Z+1)*b) U ∧
        EntropyBudget γ 1 (lastStart j+8) (reference γ) (H*j*b^3) U ∧
        Ent γ (H*j*b^3) (P 5) ∧
        let u := midSamples n (incoming γ (P 5))
        let d := midSamples n (sal γ (P 5))
        (∀ i, |(u i).1| ≤ 1/4 ∧ |Real.log (acousticC γ (u i).1 (d i))| ≤ b/8) ∧
        ∀ {D : ℝ}, E ≤ D → Forward γ C D c b j a u d := by
  obtain ⟨J,G,α,hJ,hG,hα,hfive⟩ := traced_five hg
  obtain ⟨s,K,hs,hs',hK,hgo⟩ := marked_trains hg hG hZ
  obtain ⟨ζ,E,hζ,hE,hprep⟩ := Trains.prepare hg hJ
  obtain ⟨ξ,Q,hξ,hQ,hgrid⟩ := speed_test hg
  obtain ⟨δ,D,hδ,hD,hst⟩ := complete hg hJ
  have hK' := zero_lt_one.trans_le hK
  let η := min 1 (min α (min ζ (min ξ (min (1/(16*Q)) δ))))
  refine ⟨J,G,K,s,η,max E (max K Z),K+2*Z+5*D,hJ,hG,hK,hs,hs',by unfold η; positivity,
    hE.trans_le (le_max_left _ _),by positivity,?_⟩
  intro n j C b c f a hn hj hc hc' hb hb' hj' hf ha launch
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ : c ≤ 1 ∧ c ≤ α ∧ c ≤ ζ ∧ c ≤ ξ ∧ c ≤ 1/(16*Q) ∧ c ≤ δ := by
    simpa only [η,le_min_iff] using hc'
  have hb₀ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans h₀)
  have hbc := mul_le_of_le_one_right hc.le hb₀
  have hG' := zero_lt_one.trans_le hG
  obtain ⟨L,R,F,M,X,W,hi,hl,hr,h,hrec⟩ := hgo a hj hc h₀ hb hb' hj' hf ha launch
  have hcut : G^5*(c*b/G^5) ≤ c*b := by rw [mul_div_cancel₀ _ (by positivity : G^5 ≠ 0)]
  obtain ⟨P,Y,hp,hu,_,htr⟩ := hfive hb hb₀ (by positivity) hcut h₁ (h.full j le_rfl).norm
  obtain ⟨U,hsu,he,he'⟩ := hst hj hK' hZ hc h₀ hb (hbc.trans h₅) h hp hu
  rw [hi] at hsu
  have hle : max (Z*b) (c*b) ≤ (Z+1)*b :=
    max_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le)
      (mul_le_mul_of_nonneg_right (h₀.trans (le_add_of_nonneg_left hZ.le)) hb.le)
  refine ⟨L,R,F,M,X,W,P,Y,U,hi,hl,hr,h,hrec,hp,hu,hsu,
    htr hsu.last hsu.piece.time,duration hj,(hsu.piece.widen hle).budget,he,he',?_,?_⟩
  · intro i
    obtain ⟨hq,hχ⟩ := hgrid hn (mul_pos hc hb) (hbc.trans h₃) hu.final i
    have hq' := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 16*Q)).mp h₄) hb.le
    exact ⟨hq.trans (by linarith only [hq',hb₀]),hχ.trans (by linarith only [hq'])⟩
  intro D' hd
  obtain ⟨he₀,hk,hz⟩ : E ≤ D' ∧ K ≤ D' ∧ Z ≤ D' := by simpa only [max_le_iff] using hd
  exact hprep he₀ (hbc.trans h₂) (h.recorded hl hr hrec) (h.first hk hc hb)
    (by rw [hp]) (by rw [hp]; exact (h.last hz hj).2) hu.toChain

open IncidentStrip12

/-- The trial supplies the physical trace and the fixed-grid estimate
for that same trace. This is a pointwise construction in the signed
strength, with no continuity assertion for the choice. -/
theorem marked_forward (hg : 1 < γ) (hZ : 0 < Z) :
    ∃ s η E H : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < η ∧ 0 < E ∧ 0 < H ∧
    ∀ {n j : ℕ} {C b c : ℝ} {f : Profile} (a : Strengths n),
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → ‖a‖ ≤ √c*b → MarkedLaunch γ Z C c b n →
      ∃ (U : Path) (w : Profile),
        SliceEq 1 (U 0) f ∧ Admissible γ 1 (lastStart j+8) U ∧
        Budget 1 (lastStart j+8) (reference γ) ((Z+1)*b) U ∧
        EntropyBudget γ 1 (lastStart j+8) (reference γ) (H*j*b^3) U ∧
        Near 1 (reference γ) (c*b) w ∧ Ent γ (H*j*b^3) w ∧
        Captured γ b (lastStart j) U w ∧
        (∀ i, |(pairs n γ w i).1| ≤ 1/4 ∧ |log (acousticC γ (pairs n γ w i).1 (IncidentStrip12.ent n γ w i))| ≤ b/8) ∧
        ∀ {D : ℝ}, E ≤ D → Forward γ C D c b j a (pairs n γ w) (IncidentStrip12.ent n γ w) := by
  obtain ⟨J,G,K,s,η,E,H,_,_,_,hs,hs',hη,hE,hH,go⟩ := marked_stitch hg hZ
  refine ⟨s,η,E,H,hs,hs',hη,hE,hH,?_⟩
  intro n j C b c f a hn hj hc hc' hb hb' hj' hf ha launch
  obtain ⟨L,R,F,M,X,W,P,Y,U,_,_,_,_,_,_,hY,hU,htr,_,hB,hent,he,hv,hrec⟩ :=
    go a hn hj hc hc' hb hb' hj' hf ha launch
  exact ⟨U,P 5,hU.piece.start,hU.piece.admissible,hB,hent,hY.final,he,htr,hv,hrec⟩

end Glass.Green12

