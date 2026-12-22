import Packets12
import Modulus12

open Real Set Filter
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open Walk12 Walk12.Chain New12 Initial12 Evolution12 Interaction12 StartRow12 Refine12
variable {γ D ε : ℝ} {K : Set Point}

/-- At every approximation level the same tracked history supplies the
trajectory, the layout and all three estimates on the main discontinuity. -/
theorem actual (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ α C B L R : ℝ, 0 < α ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 0 < R ∧ R = scale C D L B ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (d : TrainData n c b),
    0 < b → b ≤ α → b ≤ c → c ≤ 1 → R*√c ≤ 1/256 →
    Near 1 (reference γ) (c*b) f →
    let g := fun x => New12.train γ b d.w d.z f (x-3)
    let V := B*initialSize (reference γ) f
    let r := R*√c*b
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ (m : ℕ) (δ η : ℝ), 0 < δ → δ ≤ r →
      η ∈ Ioc (0:ℝ) (1/2) → ∃ (a : SlabData) (x : Chain) (J : ℕ)
        (p : x.Complete γ δ ε C 4 K J m a) (q : Layout d L V η (x.b 0)),
        mass a ≤ 8*b+V ∧ l1 4 (slabProfile γ (x.b 0) 0) g ≤ e m + η ∧
        ∀ k ≤ x.n, x.t k ≤ 2 → 0 < p.walk.labels.weight (p.walk.key q.main) k ∧ ∃ l : Fin (x.b k).m,
          p.walk.labels.loc k (p.walk.key q.main) = l.val ∧
          orientation ((x.b k).f l) = -1 ∧ |size ((x.b k).f l) - b| ≤ 2*r ∧
          ‖(x.b k).p (l.val+1)-base γ‖ ≤ r ∧ |(x.b k).s l - chi γ b| ≤ 7*r := by
  obtain ⟨ρ,C,hρ,hC,go⟩ := guarded_walk H hK
  obtain ⟨α,L,B,hα,_,hL,hB,hm⟩ := train_mesh H hC.le hρ
  have hD := H.lip.1
  have hR : 0 < scale C D L B := by unfold scale coeff; positivity
  refine ⟨min α (1/8),C,B,L,scale C D L B,by positivity,hC,hB,hL,hR,rfl,?_⟩
  intro n c b f d hb hb' hbc hc hs hf g V r
  obtain ⟨hal,hb₀⟩ := le_min_iff.mp hb'
  have hc₀ := hb.trans_le hbc
  have hf' : Near 1 (reference γ) b f :=
    ⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hb.le hc))⟩
  obtain ⟨_,_,e,he,ha⟩ := hm d hb hal hc hf'
  refine ⟨e,he,?_⟩
  intro m δ η hd hδ hη
  obtain ⟨a,v,ha',hmass,hsmall,hcut,⟨P⟩,he'⟩ := ha m δ η hd hη
  obtain ⟨x,p⟩ := go m hd ha' hsmall hcut
  obtain ⟨u,hu⟩ := p.first
  have hv : 0 ≤ V := mul_nonneg hB.le ENNReal.toReal_nonneg
  have hv' : V ≤ B*(c*b) := mul_le_mul_of_nonneg_left
    (exact_initial_size (mul_nonneg hc₀.le hb.le) hf).2.1 hB.le
  have hx : mass (x.b 0) = mass a := by rw [hu]; rfl
  let q : Layout d L V η (x.b 0) := hu.symm ▸ P.restartAt u
  refine ⟨a,x,_,p,q,hmass,by rw [p.profile]; exact he',?_⟩
  obtain ⟨hl,hh⟩ := small_error hc₀ hc hb hbc hC.le hD.le hL.le hB.le hv hv'
  have hr : r ≤ 1/256*b := mul_le_mul_of_nonneg_right hs hb.le
  exact Layout.control p.walk p.selected H q hC.le (by rw [hx]; exact hsmall)
    (hx.trans_le hmass) hη.2 ⟨hb.le,hb₀⟩ (by linarith only [hr,hb₀]) hδ
    (by linarith only [hr,hb]) hl hh
end Glass.TrainMesh12
