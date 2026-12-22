import JointClear12
import SoundField12
import Relay12
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ ε D C B L R Z J c b : ℝ} {K : Set Point} {n : ℕ}

structure TrainFamily (γ ε D C B L R Z J c b : ℝ) (K : Set Point)
    (n : ℕ) (w : Fin n → ℝ) (f : Profile) where
  data : ↥(offsets n) → TrainData n c b
  weights : ∀ a, (data a).w = w
  positions : ∀ a, (data a).z = a.val
  U : ↥(offsets n) → Path
  W : ↥(offsets n) → Path
  Y : ↥(offsets n) → ℝ → ℝ
  leg : ∀ a, Relay12.Leg γ Z (data a) f (fun x => U a 6 (x+3)) (U a)
  admissible : ∀ a, Admissible γ 6 8 (W a)
  integrable : ∀ a, TimeContinuous 6 8 (W a)
  same : ∀ a t, t ∈ Icc (0:ℝ) 8 → SliceEq 4 (U a t) (W a t)
  start : ∀ a, Y a 0 = 0
  motion : ∀ a, MainMotion γ b (R*√c*b) (Y a)
  clear : ∀ a t, t ∈ Icc (0:ℝ) 2 → Clear γ b (J*c*b) ((D+4)*(R*√c*b)) (Y a t+3) (W a t)
  sequence : ∀ a, ∃ (F : ℕ → Path) (X : ℕ → ℝ → ℝ) (k : ℕ → ℕ),
    StrictMono k ∧
    (∀ m, Nonempty (Passage (data a) K γ ((R*√c*b)*mesh m) ε C L
       (B*initialSize (reference γ) f) (mesh m/2) (R*√c*b) m (F m) (X m))) ∧
    TendstoUniformlyOn (fun j t => X (k j) t-3) (Y a) atTop (Icc (0:ℝ) 2) ∧
    (∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 8, l1 6 (F (k j) t) (W a t) < ζ)

variable {w : Fin n → ℝ} {f : Profile}

theorem family_exists (H : Box γ D ε K) (hk : IsCompact K) :
    ∃ α C B L R Z J : ℝ, 0 < α ∧ 0 < C ∧ 0 < B ∧ 0 < L ∧ 1 ≤ R ∧ 0 < Z ∧ 0 < J ∧ R = scale C D L B ∧
    ∀ {n : ℕ} {c b : ℝ} {w : Fin n → ℝ} {f : Profile},
      0 < b → b ≤ α → b ≤ c → c ≤ 1 → (D+4)*R*√c ≤ 1/256 →
      Near 1 (reference γ) (c*b) f → (∀ i, 0 ≤ w i) → (∑ i,w i ≤ √c*b) →
      Nonempty (TrainFamily γ ε D C B L R Z J c b K n w f) := by
  obtain ⟨α,C,B,L,R,Z,J,hα,hC,hB,hL,hR,hZ,hJ,hr,go⟩ := joint_clear H hk
  refine ⟨α,C,B,L,R,Z,J,hα,hC,hB,hL,hR,hZ,hJ,hr,?_⟩
  intro n c b w f hb hb' hbc hc hs hf hw hsum
  let d (a : ↥(offsets n)) : TrainData n c b :=
    ⟨w,a.val,hw,hsum,a.property.2,fun i => ⟨a.property.1.1 i,a.property.1.2 i⟩⟩
  choose U W Y F X k hU hT hinit hbd hW hβ he hy hm hk hp hx hlim hclear using
    fun a => go (d a) hb hb' hbc hc hs hf
  exact ⟨⟨d,fun _ => rfl,fun _ => rfl,U,W,Y,
    (fun a => ⟨hU a,hT a,hinit a,hbd a,rfl⟩),hW,
    (fun a => (Classical.choose_spec (hβ a)).1),he,hy,hm,hclear,
    fun a => ⟨F a,X a,k a,hk a,hp a,hx a,hlim a⟩⟩⟩
end Glass.TrainMesh12

namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ ε D C B L R Z J c b : ℝ} {K : Set Point} {n : ℕ}
  {w : Fin n → ℝ} {f : Profile}

theorem TrainFamily.common_compact (p : TrainFamily γ ε D C B L R Z J c b K n w f)
    (hg : 1 < γ) (hk : IsCompact K) :
    ∃ S : Set State, IsCompact S ∧ S ⊆ {z | Physical γ z} ∧
    ∀ a t, t ∈ Icc (0:ℝ) 2 → ∀ᵐ y ∂dx 6, p.W a t y ∈ S := by
  let S := insert (reference γ) (rowGas γ '' K)
  have hS : IsCompact S := (hk.image (rowGas_smooth γ).continuous).insert _
  have hp : S ⊆ {z | Physical γ z} := by
    rintro z (rfl|⟨q,_,rfl⟩)
    · exact physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
    exact gasState_physical hg _ _ _
  refine ⟨S,hS,hp,?_⟩
  intro a t ht
  obtain ⟨F,X,k,hk',hpass,hx,hlim⟩ := p.sequence a
  let A m := Classical.choice (hpass m)
  have hrow (m : ℕ) : ∀ y, F m t y ∈ S := by
    obtain ⟨j,hj,hu,_,_⟩ := (A m).slab t ht
    exact ((A m).range hj hu).2
  have ht' : t ∈ Icc (0:ℝ) 8 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  have hi (m : ℕ) : Integrable (F m t) (dx 6) := by
    obtain ⟨M,B,hE⟩ := (A m).evolves
    obtain ⟨_,_,est⟩ := anchored_estimates hg hk
    exact ((est (by norm_num) (by norm_num) le_rfl (hE.trial 6)).1.2 t ht').1
  have hl : Tendsto (fun j => l1 6 (F (k j) t) (p.W a t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hlim e he] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hj t ht'
  obtain ⟨σ,hσ,hconv⟩ := trace_subsequence (fun j => hi (k j)) (p.integrable a t ht').1 hl
  filter_upwards [hconv] with x hx
  exact hS.isClosed.mem_of_tendsto hx (Eventually.of_forall fun j => hrow (k (σ j)) x)
end Glass.TrainMesh12


namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ ε D C B L R Z J c b : ℝ} {K : Set Point} {n : ℕ}
  {w : Fin n → ℝ} {f : Profile}

theorem Passage.initial_tail {δ η r V : ℝ} {d : TrainData n c b} {m : ℕ}
    {F : Path} {X : ℝ → ℝ} (p : Passage d K γ δ ε C L V η r m F X)
    (y : ℝ) (hy : 4 ≤ y) : F 0 y = reference γ := by
  have h0 : (0:ℝ) ∈ Icc 0 2 := by norm_num
  obtain ⟨M,A,hE⟩ := p.evolves
  have hz := p.p.walk.start
  have hr := (hE.2.2.2.2 0 (Nat.zero_le _))
  have ht : 0 ∈ Icc (p.x.t 0) (p.x.t (0+1)) :=
    ⟨hz.le,by rw [← hz]; exact (p.p.walk.rows 0 (Nat.zero_le _)).time⟩
  rw [(hr.1 0 ht).2,slabProfile]
  have hx : ∀ j : Fin (p.x.b 0).m, slabPos (p.x.b 0) 0 j ≤ y := by
    intro j
    have h := p.p.walk.window j.val j.isLt
    rw [hz] at h
    exact (show slabPos (p.x.b 0) 0 j ≤ 4 from by simpa [pos,j.isLt] using h.2).trans hy
  have he : (Finset.univ.filter fun j : Fin (p.x.b 0).m => slabPos (p.x.b 0) 0 j ≤ y) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => hx j
  change slabState γ (p.x.b 0) (Finset.univ.filter fun j => slabPos (p.x.b 0) 0 j ≤ y).card = reference γ
  rw [he,Finset.card_univ,Fintype.card_fin,slabState]
  have htail : (p.x.b 0).p (p.x.b 0).m = (p.x.b 0).p 0 := hr.2.2.2.2.2.1
  rw [htail]
  exact hr.2.2.2.2.1

theorem TrainFamily.initial_full (p : TrainFamily γ ε D C B L R Z J c b K n w f)
    (hg : 1 < γ) (hk : IsCompact K) (a : ↥(offsets n)) :
    SliceEq 6 (p.W a 0) (fun x => New12.train γ b w a.val f (x-3)) := by
  have h0 : (0:ℝ) ∈ Icc 0 8 := by norm_num
  have hleft : SliceEq 4 (p.W a 0) (fun x => New12.train γ b w a.val f (x-3)) := by
    have h := (p.same a 0 h0).symm.trans (p.leg a).data
    rw [p.weights a,p.positions a] at h
    exact h
  obtain ⟨F,X,k,hk',hpass,hx,hlim⟩ := p.sequence a
  have hi (j : ℕ) : Integrable (F (k j) 0) (dx 6) := by
    obtain ⟨M,B,hE⟩ := (Classical.choice (hpass (k j))).evolves
    obtain ⟨_,_,est⟩ := anchored_estimates hg hk
    exact ((est (by norm_num) (by norm_num) le_rfl (hE.trial 6)).1.2 0 h0).1
  have hl : Tendsto (fun j => l1 6 (F (k j) 0) (p.W a 0)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hlim e he] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
    exact hj 0 h0
  obtain ⟨σ,_,hconv⟩ := trace_subsequence hi (p.integrable a 0 h0).1 hl
  have hleft' : ∀ᵐ x ∂volume, x ∈ Ioo (0:ℝ) 4 → p.W a 0 x = New12.train γ b w a.val f (x-3) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hleft
  filter_upwards [ae_restrict_of_ae hleft',hconv,ae_restrict_mem measurableSet_Ioo] with x he ht hx
  by_cases hh : x < 4
  · exact he ⟨hx.1,hh⟩
  have htail : ∀ j, F (k (σ j)) 0 x = reference γ := fun j =>
    (Classical.choice (hpass (k (σ j)))).initial_tail x (le_of_not_gt hh)
  have hconst : Tendsto (fun j => F (k (σ j)) 0 x) atTop (𝓝 (reference γ)) := by
    simpa only [htail] using (tendsto_const_nhds (x := reference γ) (f := (atTop : Filter ℕ)))
  have eq := tendsto_nhds_unique ht hconst
  rw [eq,New12.train,ite_eq_right,ite_eq_right]
  · exact fun hx => hh (by linarith only [hx.2])
  exact fun hx => hh (by linarith only [hx.2])
end Glass.TrainMesh12

