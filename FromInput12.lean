import GridPiece12
import Launch12

/-! All launch offsets are parameters of the *same* trial. The entropy
records are only used at the common fixed point. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 Launch12 IncidentStrip12
variable {γ b c J G K Z C D R : ℝ} {n j : ℕ} {f : Profile} {a : Strengths n}

abbrev Locations (j n : ℕ) := (Fin j → ↥(offsets n)) × (Fin j → ↥(offsets n))

structure Issued (γ b c J G K Z : ℝ) (j : ℕ) (f : Profile) (a : Strengths n) (z : Locations j n) where
  L : Fin j → TrainData n c b
  R : Fin j → TrainData n c b
  input : ∀ i, (L i).w = Trains.left a ∧ (L i).z = (z.1 i).val ∧
    (R i).w = Trains.right a ∧ (R i).z = (z.2 i).val
  F : ℕ → Profile
  M : Fin j → Profile
  X : Fin j → Path
  W : Fin j → Path
  P : ℕ → Profile
  Y : ℕ → Path
  start : F 0 = f
  run : Relay12.Run γ K Z (c*b/G^5) L R F M X W
  restart : P 0 = F j
  five : Restarted γ J c b P Y
  trace : Retained γ b (Y 4) (P 5)

variable {z : Locations j n}
def Issued.recorded (p : Issued γ b c J G K Z j f a z) (C : ℝ) :=
  Recorded γ C p.L p.R p.F p.M p.X p.W

theorem issued_exists (hg : 1 < γ) :
    ∃ J G K Z s η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < Z ∧ 0 < s ∧ s ≤ 1 ∧ 0 < η ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} {a : Strengths n},
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → ‖a‖ ≤ √c*b →
      ∀ z : Locations j n, Nonempty (Issued γ b c J G K Z j f a z) := by
  obtain ⟨J,G,K,Z,s,η,_,hJ,hG,hK,hZ,hs,hs',hη,_,go⟩ := traced_combine hg
  refine ⟨J,G,K,Z,s,η,hJ,hG,hK,hZ,hs,hs',hη,?_⟩
  intro n j b c f a hn hj hc hc' hb hb' hj' hf ha z
  let data := fun i => Trains.pair ha (z.1 i).property.2 (z.2 i).property.2
    (fun k => ⟨(z.1 i).property.1.1 k,(z.1 i).property.1.2 k⟩)
    (fun k => ⟨(z.2 i).property.1.1 k,(z.2 i).property.1.2 k⟩)
  let L := fun i => (data i).1
  let R := fun i => (data i).2
  obtain ⟨F,M,X,W,P,Y,hi,hr,h₀,hy,ht,_⟩ := go L R hn hj hc hc' hb hb' hj' hf
  exact ⟨⟨L,R,fun _ => ⟨rfl,rfl,rfl,rfl⟩,F,M,X,W,P,Y,hi,hr,h₀,hy,ht⟩⟩

theorem issued_fixed (hg : 1 < γ) (hJ : 1 ≤ J) (hK : 1 ≤ K) (hZ : 0 < Z) :
    ∃ η H E : ℝ, 0 < η ∧ 0 < H ∧ 0 < E ∧
    ∀ {n j : ℕ} {b c G C D : ℝ} {f : Profile} {a : Strengths n} {z : Locations j n},
    0 < j → 0 < c → c ≤ 1 → 0 < b → c*b ≤ η → E ≤ D →
    ∀ p : Issued γ b c J G K Z j f a z, p.recorded C →
      Forward γ C D c b j a (pairs n γ (p.P 5)) (IncidentStrip12.ent n γ (p.P 5)) ∧
      ∃ U, IncidentPiece γ b c (lastStart j) (Z+1) H j f (p.P 5) U := by
  obtain ⟨δ,E,hδ,hE,prep⟩ := Trains.prepare hg hJ
  obtain ⟨ε,B,hε,hB,st⟩ := complete hg hJ
  have hK' := zero_lt_one.trans_le hK
  refine ⟨min δ ε,K+2*Z+5*B,max E (max K Z),lt_min hδ hε,by positivity,
    hE.trans_le (le_max_left _ _),?_⟩
  intro n j b c G C D f a z hj hc hc' hb hcb hD p recs
  obtain ⟨he,hk,hz⟩ : E ≤ D ∧ K ≤ D ∧ Z ≤ D := by simpa only [max_le_iff] using hD
  have hr := p.run.recorded (a := a) (fun i => (p.input i).1) (fun i => (p.input i).2.2.1) recs
  refine ⟨prep he (hcb.trans (min_le_left _ _)) hr (p.run.first hk hc hb)
    (by rw [p.restart]) (by rw [p.restart]; exact (p.run.last hz hj).2) p.five.toChain,?_⟩
  obtain ⟨U,hu,hent,hf⟩ := st hj hK' hZ hc hc' hb (hcb.trans (min_le_right _ _))
    p.run p.restart p.five
  rw [p.start] at hu
  have hle : max (Z*b) (c*b) ≤ (Z+1)*b :=
    max_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le)
      (mul_le_mul_of_nonneg_right (hc'.trans (le_add_of_nonneg_left hZ.le)) hb.le)
  exact ⟨U,hu.piece.start,hu.piece.admissible,(hu.piece.widen hle).budget,hent,
    p.five.final,hf,p.trace hu.last hu.piece.time⟩

end Glass.Green12
