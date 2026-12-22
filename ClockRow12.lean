import LateWalk12
import WeightPlan12

/-! Time translation of a pair of finite histories. Positions, profiles
and alignment at actual vertices are preserved exactly. The auxiliary
clocks of the two runs can have different origins. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12 Evolution12.Run
variable {G H : FrontHistory}
  {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {γ X δ C δ' C' S κ T M A A' B B' u v : ℝ} {K : Set Point} {m m' k l : ℕ}
  {U V : Path}
  (a : Run G ι γ X δ C S K m) (b : Run H η γ X δ' C' S K m')

def clockRow (a : SlabData) (u : ℝ) : SlabData :=
  {a with a := slabPos a u}

def clock (G : FrontHistory) (u : ℝ) : FrontHistory :=
  ⟨G.N,fun k => G.t k-u,fun k => clockRow (G.b k) u⟩

theorem clock_pos (G : FrontHistory) (u : ℝ) (k : ℕ) (t : ℝ) :
    slabPos ((clock G u).b k) t = slabPos (G.b k) (u+t) := by
  funext i
  change (G.b k).a i + (G.b k).s i*u + (G.b k).s i*t =
    (G.b k).a i + (G.b k).s i*(u+t)
  ring

theorem clock_span (G : FrontHistory) (u : ℝ) (k : ℕ) (t : ℝ) :
    t ∈ span (clock G u) k ↔ u+t ∈ span G k := by
  simp only [clock,span,mem_Icc,sub_le_iff_le_add,le_sub_iff_add_le,add_comm t u]

theorem clock_faces (hu : G.Evolves γ δ A B S K (reference γ) U) (h₀ : 0 ≤ u) :
    Faces γ (clock G u) (fun t => U (u+t)) where
  mono := by
    intro i hi j hj hij
    change G.t i-u ≤ G.t j-u
    exact sub_le_sub (hu.2.1 hi hj hij) le_rfl
  start := by change G.t 0-u ≤ 0; rw [hu.2.2.1]; linarith
  row := by
    intro k hk t ht
    obtain ⟨hm,he⟩ := (hu.2.2.2.2 k hk).1 _ ((clock_span G u k t).mp ht)
    rw [clock_pos,he]
    refine ⟨hm,?_⟩
    unfold slabProfile
    rw [clock_pos]
    rfl
  tail := fun k hk =>
    ⟨(hu.2.2.2.2 k hk).2.2.2.2.1,(hu.2.2.2.2 k hk).2.2.2.2.2.1⟩

variable {q c₀ : Connector}
  (hu : G.Evolves γ δ A B S K (reference γ) U) (hv : H.Evolves γ δ' A' B' S K (reference γ) V)

theorem clock_cost (hq : ZeroConnector q) (hk : k ≤ G.N) (hl : l ≤ H.N)
    (κ u v t : ℝ) (ha : Monotone (slabPos ((clock G u).b k) t))
    (hb : Monotone (slabPos ((clock H v).b l) t)) :
    let f := fun z => density a b q κ k l (rank (slabPos ((clock G u).b k) t) z)
      (rank (slabPos ((clock H v).b l) t) z)
    Integrable f ∧ (∫ z, f z) =
      cost ((clock G u).b k) ((clock H v).b l) (density a b q κ k l) t :=
  table_integral ha hb (corner_zero a b hq hk hl κ).1 (corner_zero a b hq hk hl κ).2

private theorem clock_time (x y : ℝ) : x + (y-x) = y := by ring

theorem clock_event_X (hg : 1 < γ) (hq : ZeroConnector q) (hκ : 0 ≤ κ)
    (hk : k < G.N) (hl : l ≤ H.N)
    (hb : Monotone (slabPos ((clock H v).b l) (G.t (k+1)-u))) :
    cost ((clock G u).b (k+1)) ((clock H v).b l) (density a b q κ (k+1) l) (G.t (k+1)-u) ≤
      cost ((clock G u).b k) ((clock H v).b l) (density a b q κ k l) (G.t (k+1)-u) := by
  have h₁ : Monotone (slabPos ((clock G u).b k) (G.t (k+1)-u)) := by
    rw [clock_pos,clock_time]
    exact (a.faces k hk.le).2
  have h₂ : Monotone (slabPos ((clock G u).b (k+1)) (G.t (k+1)-u)) := by
    rw [clock_pos,clock_time]
    exact (a.faces (k+1) hk).1
  obtain ⟨hi,he⟩ := clock_cost a b hq hk.le hl κ u v _ h₁ hb
  obtain ⟨hi',he'⟩ := clock_cost a b hq (k := k+1) hk hl κ u v _ h₂ hb
  rw [← he',← he]
  simp only [clock_pos,clock_time] at hi hi' ⊢
  exact integral_mono hi' hi (fun z => density_left a b q hg hκ hk l _ z)

theorem clock_event_Y (hg : 1 < γ) (hq : ZeroConnector q) (hκ : 0 ≤ κ)
    (hk : k ≤ G.N) (hl : l < H.N)
    (ha : Monotone (slabPos ((clock G u).b k) (H.t (l+1)-v))) :
    cost ((clock G u).b k) ((clock H v).b (l+1)) (density a b q κ k (l+1)) (H.t (l+1)-v) ≤
      cost ((clock G u).b k) ((clock H v).b l) (density a b q κ k l) (H.t (l+1)-v) := by
  have h₁ : Monotone (slabPos ((clock H v).b l) (H.t (l+1)-v)) := by
    rw [clock_pos,clock_time]
    exact (b.faces l hl.le).2
  have h₂ : Monotone (slabPos ((clock H v).b (l+1)) (H.t (l+1)-v)) := by
    rw [clock_pos,clock_time]
    exact (b.faces (l+1) hl).1
  obtain ⟨hi,he⟩ := clock_cost a b hq hk hl.le κ u v _ ha h₁
  obtain ⟨hi',he'⟩ := clock_cost a b hq hk (l := l+1) hl κ u v _ ha h₂
  rw [← he',← he]
  simp only [clock_pos,clock_time] at hi hi' ⊢
  exact integral_mono hi' hi (fun z => density_right a b q hg hκ k _ hl z)

end Glass.MixedGrid12
