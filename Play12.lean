import Relay12

/-! §6. Realize both launches of each pair at the input actually
produced by the previous launch. A single choice fixes the offsets,
the physical solution and its entropy record simultaneously. -/
noncomputable section
open Set Real MeasureTheory
open scoped ENNReal
namespace Glass.Relay12
open New12 New12.Trains

variable {γ Z C c b D K r : ℝ} {j n : ℕ} {f : Profile}

def MarkedLaunch (γ Z C c b : ℝ) (n : ℕ) :=
  ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ √c*b →
    ∀ {f : Profile}, Near 1 (reference γ) (c*b) f →
      ∃ (d : TrainData n c b) (U : Path), d.w = w ∧
        Leg γ Z d f (fun x => U 6 (x+3)) U ∧
        Records γ C c b d.w (sal γ (fun x => U 6 (x+3)) - sal γ f)

theorem play_marked (a : Strengths n)
    (hZ : 0 < Z) (hb : 0 < b) (hc : 0 < c) (hK : 0 < K) (hD : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1) (hrb : r ≤ c*b)
    (recov : Reconstruct γ D) (hcap : D*(4*(Z*b^2)+Cap K Z c b j (2*j)) ≤ r)
    (init : Check γ K Z c b r j 0 f) (ha : ‖a‖ ≤ √c*b) (go : MarkedLaunch γ Z C c b n) :
    ∃ (L R : Fin j → TrainData n c b), ∃ F M U W, F 0 = f ∧
      (∀ i, (L i).w = left a) ∧ (∀ i, (R i).w = right a) ∧
      Run γ K Z r L R F M U W ∧ Recorded γ C L R F M U W := by
  classical
  have hleft (i : Fin n) : 0 ≤ left a i := le_max_right _ _
  have hright (i : Fin n) : 0 ≤ right a i := le_max_right _ _
  have hsum := (split_mass a).trans_le ha
  have hl := (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hright i))).trans hsum
  have hrr := (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hleft i))).trans hsum
  let empty : TrainData n c b := ⟨left a,fun _ => 0,hleft,hl,monotone_const,
    fun _ => ⟨le_rfl,by norm_num⟩⟩
  have step (k : ℕ) (g : Profile) :
      ∃ (l s : TrainData n c b) (y z : Profile) (u w : Path),
      ∀ _ : k < j, Check γ K Z c b r j (2*k) g →
        l.w = left a ∧ s.w = right a ∧
        Leg γ Z l g y u ∧ Leg γ Z s (reverse y) (reverse z) w ∧
        Records γ C c b l.w (sal γ (fun x => u 6 (x+3)) - sal γ g) ∧
        Records γ C c b s.w (sal γ (fun x => w 6 (x+3)) - sal γ (reverse y)) ∧
        Check γ K Z c b r j (2*k+1) y ∧ Check γ K Z c b r j (2*(k+1)) z := by
    by_cases h : k < j ∧ Check γ K Z c b r j (2*k) g
    · obtain ⟨l,u,hl',hu,ru⟩ := go (left a) hleft hl
        (f := g) ⟨h.2.norm.1,h.2.norm.2.trans (ENNReal.ofReal_le_ofReal hrb)⟩
      let y := fun x => u 6 (x+3)
      have hy := h.2.advance hu (by omega) hZ hb hc hK hD hr' recov hcap
      have hm := hy.flip hr hZ hb
      obtain ⟨s,w,hs,hw,rw'⟩ := go (right a) hright hrr
        (f := reverse y) ⟨hm.norm.1,hm.norm.2.trans (ENNReal.ofReal_le_ofReal hrb)⟩
      have hz := hm.advance hw (by omega) hZ hb hc hK hD hr' recov hcap
      refine ⟨l,s,y,reverse (fun x => w 6 (x+3)),u,w,fun _ _ =>
        ⟨hl',hs,hu,by rw [twice]; exact hw,ru,rw',hy,?_⟩⟩
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      exact hz.flip hr hZ hb
    exact ⟨empty,empty,g,g,fun _ => g,fun _ => g,fun hk hg => (h ⟨hk,hg⟩).elim⟩
  choose L R Y T U W H using step
  let F : ℕ → Profile := Nat.rec f T
  have ok (k : ℕ) (hk : k ≤ j) : Check γ K Z c b r j (2*k) (F k) := by
    induction k with
    | zero => exact init
    | succ k ih => exact (H k (F k) hk (ih (by omega))).2.2.2.2.2.2.2
  have pair (i : Fin j) := H i.val (F i.val) i.isLt (ok _ i.isLt.le)
  exact ⟨fun i => L i.val (F i.val),fun i => R i.val (F i.val),F,
    fun i => Y i.val (F i.val),fun i => U i.val (F i.val),fun i => W i.val (F i.val),
    rfl,fun i => (pair i).1,fun i => (pair i).2.1,
    ⟨fun i => (pair i).2.2.1,fun i => (pair i).2.2.2.1,ok,fun i => (pair i).2.2.2.2.2.2.1⟩,
    fun i => (pair i).2.2.2.2.1,fun i => (pair i).2.2.2.2.2.1⟩

/-- Iterate the marked launches without giving up the radius needed
for the five terminal passages. The entrance profile of a reflected
leg is the actual reflected exit profile of its paired launch. -/
theorem marked_trains (hg : 1 < γ) {G : ℝ} (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ s K : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ K ∧
    ∀ {n j : ℕ} {C b c : ℝ} {f : Profile} (a : Strengths n),
      0 < j → 0 < c → c ≤ 1 → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → ‖a‖ ≤ √c*b → MarkedLaunch γ Z C c b n →
      ∃ (L R : Fin j → TrainData n c b), ∃ F M U W, F 0 = f ∧
        (∀ i, (L i).w = left a) ∧ (∀ i, (R i).w = right a) ∧
        Run γ K Z (c*b/G^5) L R F M U W ∧ Recorded γ C L R F M U W := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ξ,K₀,hξ,hK₀,hq⟩ := initial_coordinates hg hp
  let K := K₀+1
  have hK : 1 ≤ K := le_add_of_nonneg_left hK₀.le
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨D,hD,recov⟩ := recover hg
  have hD' := zero_lt_one.trans_le hD
  have hG' := zero_lt_one.trans_le hG
  let s := min 1 (min ξ (1/(G^5*(D*(4*Z+K+2*Z)))))
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s,K,hs,min_le_left _ _,hK,?_⟩
  intro n j C b c f a hj hc hc' hb hb' hj' hf ha go
  have hbs := hb'.trans (mul_le_of_le_one_right hs.le hc')
  obtain ⟨h₁,h₂,_⟩ : b ≤ 1 ∧ b ≤ ξ ∧ b ≤ 1/(G^5*(D*(4*Z+K+2*Z))) := by
    simpa only [s,le_min_iff] using hbs
  have hcut : s ≤ 1/(G^5*(D*(4*Z+K+2*Z))) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hr,hr',hi,hcap⟩ := scales hG hD hK hZ hcut hb hc hc' hb' hj'
  have hpos : 0 < c*j*b^3 := by positivity
  obtain ⟨z,he,_,_,_,_,hscalar⟩ := hq hpos (hi.trans (hr'.trans h₂)) hf
  have hle : K₀*(c*j*b^3) ≤ Cap K Z c b j 0 := by
    simp only [Cap,Nat.cast_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos.le
  have hsal : Sal γ (Cap K Z c b j 0) f :=
    ⟨sal γ z,he.mono (fun _ e => congrArg (entropy γ) e),
      fun x hx => (hscalar.1 x hx).trans hle,
      hscalar.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  exact play_marked a hZ hb hc hK' hD hr (hr'.trans h₁)
    (div_le_self (by positivity) (one_le_pow₀ hG)) recov hcap
    ⟨hsal,⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal hi)⟩,fun h => (lt_irrefl _ h).elim⟩ ha go

end Glass.Relay12

