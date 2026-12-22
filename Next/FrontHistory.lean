import Next.AnchoredTrial
import Next.EntropyRows
import Next.ScaledFlight

open Set MeasureTheory
namespace Glass

/-- N events, N+1 flights, with unscaled spatial positions. The last
flight may have length zero. States on the line use the right trace. -/
structure FrontHistory where
  N : ℕ
  t : ℕ → ℝ
  b : ℕ → SlabData

namespace FrontHistory

def Evolves (G : FrontHistory) (γ δ M B S : ℝ) (K : Set (ℝ × ℝ × ℝ)) (p : State)
    (F : Path) : Prop :=
  0 ≤ δ ∧ MonotoneOn G.t (Iic (G.N+1)) ∧ G.t 0 = 0 ∧ G.t (G.N+1) = 8 ∧
    ∀ k ≤ G.N, let b := G.b k
      (∀ t ∈ Icc (G.t k) (G.t (k+1)), Monotone (slabPos b t) ∧ F t = slabProfile γ b t) ∧
      (∀ i : Fin b.m, (b.f i).OnRow γ δ S K (b.p i.val) (b.p (i.val+1)) (b.s i)) ∧
      (∑ i, (b.f i).physicalMass) ≤ M ∧ (∑ i, (b.f i).extra) ≤ B ∧
      slabState γ b 0 = p ∧ b.p b.m = b.p 0 ∧
      (∀ i, |b.s i| ≤ S) ∧ ∀ i, SignedMotion (b.f i) (b.s i)

noncomputable def stopped (G : FrontHistory) (γ L : ℝ) (p : State) (F : Path)
    (n : ℕ) (u : ℝ) : EntropyRows where
  N := n+1
  t := fun k => min (G.t k) u
  m := fun k => (G.b k).m
  x := fun k i => slabPos (G.b k) (min (G.t k) u) i / L
  y := fun k i => slabPos (G.b k) (min (G.t (k+1)) u) i / L
  f := fun k => (G.b k).f
  S := fun k z => entropy γ (F (min (G.t k) u) (L*z)) - entropy γ p

variable {G : FrontHistory} {γ δ M B S : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {p : State} {F : Path}

theorem Evolves.trial (h : G.Evolves γ δ M B S K p F) (L : ℝ) :
    AnchoredTrial γ L 8 δ M B S K p F := by
  obtain ⟨hd,ht,h₀,h₈,hs⟩ := h
  refine ⟨hd,G.N+1,G.t,ht,h₀,h₈,?_⟩
  intro k hk
  obtain ⟨hm,hf,ha,hb,hp,_,hv,_⟩ := hs k (Nat.le_of_lt_succ hk)
  refine ⟨G.b k,?_,hf,ha,hb,hp,hv⟩
  intro t h
  obtain ⟨ho,he⟩ := hm t h
  exact ⟨ho,by rw [he]; exact Filter.EventuallyEq.rfl⟩

theorem Evolves.cover (h : G.Evolves γ δ M B S K p F) (u : ℝ) (hu : u ∈ Icc 0 8) :
    ∃ n ≤ G.N, u ∈ Icc (G.t n) (G.t (n+1)) := by
  obtain ⟨n,hn,he⟩ := partition_cover G.t (Nat.succ_pos G.N)
    (show u ∈ Icc (G.t 0) (G.t (G.N+1)) by rwa [h.2.2.1,h.2.2.2.1])
  exact ⟨n,Nat.le_of_lt_succ hn,he⟩

end FrontHistory
end Glass
