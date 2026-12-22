import WeightPiece12
import MixedWalk12
import MixedFlux12

/-! The two genuinely independent finite histories. Once the local
one-front inequalities are known, there is no global evolution,
budget, tie-breaking, or interaction estimate left to assume. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12 Evolution12.Run
variable {G H : FrontHistory}
  {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {γ X δ C δ' C' S κ T M A A' B B' : ℝ} {K : Set Point} {m m' k l : ℕ}
  {U V : Path}
  (a : Run G ι γ X δ C S K m) (b : Run H η γ X δ' C' S K m')

def weightedFlux (q c₀ : Connector) (κ : ℝ) (k l x y : ℕ) :=
  ∑ i, let u := q ((G.b k).p x) ((H.b l).p y) i
       |u| * (1 + κ * bank a b k l x y i u) * c₀ ((G.b k).p x) ((H.b l).p y) i

def cellRate (q c₀ : Connector) (κ s : ℝ) (k l x y : ℕ) :=
  ∑ i, priced κ (bank a b k l x y i) s (c₀ ((G.b k).p x) ((H.b l).p y) i)
    (q ((G.b k).p x) ((H.b l).p y) i)

theorem residual_eq (q c₀ : Connector) (κ s : ℝ) (k l : ℕ) :
    residual (density a b q κ k l) (weightedFlux a b q c₀ κ k l) s =
      cellRate a b q c₀ κ s k l := by
  funext x y
  dsimp only [residual,density,weightedFlux,cellRate,priced,defectFlux]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def ZeroConnector (q : Connector) := ∀ x i, q x x i = 0

variable {q c₀ : Connector}

include a b in
theorem corner_zero (hq : ZeroConnector q) (hk : k ≤ G.N) (hl : l ≤ H.N) (κ : ℝ) :
    density a b q κ k l 0 0 = 0 ∧
    density a b q κ k l (G.b k).m (H.b l).m = 0 := by
  have he₁ := (a.tails k hk).1.trans (b.tails l hl).1.symm
  have he₂ := (a.tails k hk).2.trans (he₁.trans (b.tails l hl).2.symm)
  simp only [density,he₂,he₁,hq _ _,abs_zero,zero_mul,Finset.sum_const_zero,and_self]

include a b in
theorem flux_corner (hq : ZeroConnector q) (hk : k ≤ G.N) (hl : l ≤ H.N) (κ : ℝ) :
    weightedFlux a b q c₀ κ k l (G.b k).m (H.b l).m =
      weightedFlux a b q c₀ κ k l 0 0 := by
  have he₁ := (a.tails k hk).1.trans (b.tails l hl).1.symm
  have he₂ := (a.tails k hk).2.trans (he₁.trans (b.tails l hl).2.symm)
  simp only [weightedFlux,he₂,he₁,hq _ _,abs_zero,zero_mul,Finset.sum_const_zero]

theorem table_cost_eq (hq : ZeroConnector q) (hk : k ≤ G.N) (hl : l ≤ H.N)
    (κ t : ℝ) (ha : Monotone (slabPos (G.b k) t)) (hb : Monotone (slabPos (H.b l) t)) :
    let f := fun z => density a b q κ k l (rank (slabPos (G.b k) t) z)
      (rank (slabPos (H.b l) t) z)
    Integrable f ∧ (∫ z, f z) = cost (G.b k) (H.b l) (density a b q κ k l) t :=
  table_integral ha hb (corner_zero a b hq hk hl κ).1 (corner_zero a b hq hk hl κ).2

theorem event_left (hg : 1 < γ) (hq : ZeroConnector q) (hκ : 0 ≤ κ)
    (hk : k < G.N) (hl : l ≤ H.N) (hb : Monotone (slabPos (H.b l) (G.t (k+1)))) :
    cost (G.b (k+1)) (H.b l) (density a b q κ (k+1) l) (G.t (k+1)) ≤
      cost (G.b k) (H.b l) (density a b q κ k l) (G.t (k+1)) := by
  obtain ⟨hi,he⟩ := table_cost_eq a b hq hk.le hl κ _ (a.faces k hk.le).2 hb
  obtain ⟨hi',he'⟩ := table_cost_eq a b hq (k := k+1) hk hl κ _ (a.faces (k+1) hk).1 hb
  rw [← he',← he]
  exact integral_mono hi' hi (fun z => density_left a b q hg hκ hk l _ z)

theorem event_right (hg : 1 < γ) (hq : ZeroConnector q) (hκ : 0 ≤ κ)
    (hk : k ≤ G.N) (hl : l < H.N) (ha : Monotone (slabPos (G.b k) (H.t (l+1)))) :
    cost (G.b k) (H.b (l+1)) (density a b q κ k (l+1)) (H.t (l+1)) ≤
      cost (G.b k) (H.b l) (density a b q κ k l) (H.t (l+1)) := by
  obtain ⟨hi,he⟩ := table_cost_eq a b hq hk hl.le κ _ ha (b.faces l hl.le).2
  obtain ⟨hi',he'⟩ := table_cost_eq a b hq hk (l := l+1) hl κ _ ha (b.faces (l+1) hl).1
  rw [← he',← he]
  exact integral_mono hi' hi (fun z => density_right a b q hg hκ k _ hl z)

structure OneFront (q c : Connector) (κ T : ℝ) : Prop where
  left : ∀ k ≤ G.N, ∀ l ≤ H.N, ∀ j : Fin (G.b k).m, ∀ y ≤ (H.b l).m,
    dx (cellRate a b q c κ ((G.b k).s j) k l) j.val y ≤
      T*(δ*((G.b k).f j).physicalMass+((G.b k).f j).extra)
  right : ∀ k ≤ G.N, ∀ l ≤ H.N, ∀ x ≤ (G.b k).m, ∀ j : Fin (H.b l).m,
    dy (cellRate a b q c κ ((H.b l).s j) k l) x j.val ≤
      T*(δ'*((H.b l).f j).physicalMass+((H.b l).f j).extra)

theorem sum_front {p : SlabData} (z : Fin p.m → ℝ) (hd : 0 ≤ δ) (hT : 0 ≤ T)
    (ha : (∑ j, (p.f j).physicalMass) ≤ 1) (hb : (∑ j, (p.f j).extra) ≤ B)
    (h : ∀ j, z j ≤ T*(δ*(p.f j).physicalMass+(p.f j).extra)) :
    (∑ j, z j) ≤ T*(δ+B) := by
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right hd ha) hb) hT

variable {a b}
  (hu : G.Evolves γ δ A B S K (reference γ) U) (hv : H.Evolves γ δ' A' B' S K (reference γ) V)

include hu hv in
theorem OneFront.local_rate (hq : ZeroConnector q) (h : OneFront a b q c₀ κ T)
    (hA : A ≤ 1) (hA' : A' ≤ 1) (hT : 0 ≤ T) (hk : k ≤ G.N) (hl : l ≤ H.N) {t : ℝ}
    (ht : t ∈ Ico (G.t k) (G.t (k+1)) ∩ Ico (H.t l) (H.t (l+1))) :
    localRate (G.b k) (H.b l) (density a b q κ k l) t ≤ T*((δ+B)+(δ'+B')) := by
  obtain ⟨ha,_,hu₁,hu₂,_⟩ := hu.2.2.2.2 k hk
  obtain ⟨hb,_,hv₁,hv₂,_⟩ := hv.2.2.2.2 l hl
  have hr := lt_min ht.1.2 ht.2.2
  rw [local_balance hr (ha _ ⟨ht.1.1,ht.1.2.le⟩).1 (ha _ ⟨ht.1.1.trans hr.le,min_le_left _ _⟩).1
    (hb _ ⟨ht.2.1,ht.2.2.le⟩).1 (hb _ ⟨ht.2.1.trans hr.le,min_le_right _ _⟩).1
    _ _ (flux_corner a b (c₀ := c₀) hq hk hl κ),mul_add]
  simp only [residual_eq]
  apply add_le_add
  · apply sum_front _ hu.1 hT (hu₁.trans hA) hu₂
    intro j
    apply h.left k hk l hl
    unfold seenX
    exact (Finset.card_filter_le _ _).trans (by simp)
  apply sum_front _ hv.1 hT (hv₁.trans hA') hv₂
  intro j
  apply h.right k hk l hl
  unfold seenY
  exact (Finset.card_filter_le _ _).trans (by simp)

structure EquivRows (a : Run G ι γ X δ C S K m) (b : Run H η γ X δ' C' S K m')
    (q : Connector) (M : ℝ) : Prop where
  bound : ∀ k ≤ G.N, ∀ l ≤ H.N, ∀ x ≤ (G.b k).m, ∀ y ≤ (H.b l).m,
    let A := ∑ i, |q ((G.b k).p x) ((H.b l).p y) i|
    distTable γ (G.b k) (H.b l) x y ≤ A ∧ A ≤ M * distTable γ (G.b k) (H.b l) x y

def OneFront.plan
    (hu : G.Evolves γ δ A B S K (reference γ) U)
    (hv : H.Evolves γ δ' A' B' S K (reference γ) V)
    (hg : 1 < γ) (hq : ZeroConnector q)
    (h : OneFront a b q c₀ κ T) (he : EquivRows a b q M)
    (hA : A ≤ 1) (hA' : A' ≤ 1) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    (hc : κ*(a.total+b.total) ≤ 1) : Plan γ (2*M) (T*((δ+B)+(δ'+B'))) G H where
  weight := density a b q κ
  bound := by
    intro i hi j hj x hx y hy
    have h₁ := density_bound a b q hκ i j x y
    have h₂ := he.bound i hi j hj x hx y hy
    refine ⟨h₂.1.trans h₁.1,h₁.2.trans ?_⟩
    rw [mul_assoc 2 M,mul_comm 2]
    have hw := mul_nonneg hκ (add_nonneg a.total_nonneg b.total_nonneg)
    exact mul_le_mul h₂.2 (by linarith) (add_nonneg zero_le_one hw)
      ((norm_nonneg _).trans (h₂.1.trans h₂.2))
  stepX := fun i hi j hj ht => event_left a b hg hq hκ hi hj
    (((hv.2.2.2.2 j hj).1 _ ht).1)
  stepY := fun i hi j hj ht => event_right a b hg hq hκ hi hj
    (((hu.2.2.2.2 i hi).1 _ ht).1)
  rate_le := fun i hi j hj _ ht => h.local_rate hu hv hq hA hA' hT hi hj ht


variable {D : ℝ}

def scaleQ (M : ℝ) (q : Connector) : Connector := fun p r i => M*q p r i

theorem scale_cell (hD : 0 < D) (a : Run G ι γ X δ C S K m) (b : Run H η γ X δ' C' S K m')
    (q c₀ : Connector) (κ s : ℝ) (k l x y : ℕ) :
    cellRate a b (scaleQ D q) c₀ κ s k l x y = D * cellRate a b q c₀ κ s k l x y := by
  unfold cellRate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold priced defectFlux scaleQ
  rw [abs_mul,abs_of_pos hD,bank_sign a b k l x y i (mul_pos_iff_of_pos_left hD)]
  ring

theorem OneFront.scaled (hD : 0 < D) (h : OneFront a b q c₀ κ T) :
    OneFront a b (scaleQ D q) c₀ κ (D*T) := by
  constructor
  · intro k hk l hl j y hy
    unfold dx
    rw [scale_cell hD,scale_cell hD,← mul_sub,mul_assoc D T]
    exact mul_le_mul_of_nonneg_left (h.left k hk l hl j y hy) hD.le
  intro k hk l hl x hx j
  unfold dy
  rw [scale_cell hD,scale_cell hD,← mul_sub,mul_assoc D T]
  exact mul_le_mul_of_nonneg_left (h.right k hk l hl x hx j) hD.le

theorem zero_scale (h : ZeroConnector q) (D : ℝ) : ZeroConnector (scaleQ D q) :=
  fun p i => by rw [scaleQ,h p i,mul_zero]

end Glass.MixedGrid12
