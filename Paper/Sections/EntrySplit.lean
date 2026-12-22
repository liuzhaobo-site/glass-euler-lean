import Paper.Sections.EarlyInjective
import Paper.Sections.PrincipalCount
import Paper.Sections.SplitLabels

/-! §9.1. Separate the quadratic contribution of earlier targets from
the linear estimates on compensators and later targets. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass

variable {γ c b H : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ}
    {κ ν : Type} [Fintype κ] [Fintype ν]
    {J : Finset (Fin L)} {tag : CellTag (Fin L) N n}
    {F : MeshRun (Fin L) κ ν N n H} {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O S : Finset κ} [Nonempty (↥S)]

def waveLeaf (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) [Nonempty (↥S)] (j : Fin (n+1)) :=
  entryLeaf F.a H₀ (meshWidth 0 N) (waveInside (fun k : S => F.d.X k) H j.val F.a.X)

def earlyMass (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) [Nonempty (↥S)] (tag : CellTag (Fin L) N n) (j : Fin (n+1))
    (q : EarlyLabels F H₀ S tag j) :=
  waveLeaf F H₀ S j (tag q.val.1 q.val.2)

def earlySquare (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) [Nonempty (↥S)] (tag : CellTag (Fin L) N n) (j : Fin (n+1)) :=
  ∑ u, (entryMass (earlyClass F H₀ S tag j) (earlyMass F H₀ S tag j) u)^2

omit [Fintype κ] [Fintype ν] in
theorem TrialRun.Seeded.entry_split (hi : F.Seeded J z tag) (j : Fin (n+1))
    (he : EntrySystem H (groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0))
      (waveInside (fun v : S => F.d.X v) H j.val F.a.X)) :
    √(entrySquare (fun v : S => F.d.X v) F.a H₀ (meshWidth 0 N) j.val) ≤
      (∑ l ∈ J, waveLeaf F H₀ S j l) +
      (∑ k : Fin (n+1) with j.val ≤ k.val, ∑ u, waveLeaf F H₀ S j (tag k u)) +
      √(earlySquare F H₀ S tag j) := by
  let p := groupWeight H₀ (meshWidth 0 N) (fun l => F.a.X l 0)
  let inside := waveInside (fun v : S => F.d.X v) H j.val F.a.X
  let P := fun l => Entered p inside l H
  let a := fun q : EarlyLabels F H₀ S tag j => tag q.val.1 q.val.2
  have ha : Function.Injective a := fun _ _ h => Subtype.ext (hi.distinct h)
  have hz (l) (h : ¬ P l) : waveLeaf F H₀ S j l = 0 := ite_eq_right h
  exact (entry_remainder (entryClass H p inside) (waveLeaf F H₀ S j) a ha
    (entryLeaf_nonneg he)).trans_eq (congrArg (· + √(earlySquare F H₀ S tag j))
      (hi.split_labels (waveLeaf F H₀ S j) P hz j))

end Glass
