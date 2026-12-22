import Paper.Sections.FirstPass
import Paper.Sections.CellCorrection

/-! §7.2. An initial ordering cannot be imposed in the original coordinates
of every input in the full box from (8.8). This checks the obsolete
all-input constraint independently of the corrected dynamics. -/
open Set
namespace Glass

/-- Only the two relevant requirements of the old trial-family interface. -/
def LegacyDynamics (H c b : ℝ) (H₀ : ℝ → ℝ) (n N : ℕ) : Prop :=
  ∃ (L : ℕ) (κ ν : Type) (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (F : MeshInput N n J H c b → MeshRun (Fin L) κ ν N n H),
    (∀ x, (F x).Seeded J x.2.val tag) ∧
    (∀ x, SharedSpeed (F x).a H₀ (meshWidth 0 N))

theorem not_legacy_dynamics {H c b : ℝ} (hH : 0 < H) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (H₀ : ℝ → ℝ) (n : ℕ) {N : ℕ} (hN : 0 < N) :
    ¬ LegacyDynamics H c b H₀ n N := by
  rintro ⟨L,κ,ν,J,tag,F,hs,ho⟩
  let W : Weights N c b :=
    ⟨fun _ => 0,fun _ => ⟨le_rfl,Real.sqrt_nonneg _⟩,by simp; positivity⟩
  let X : Fin L → ℝ := fun l => if l.val = 0 then H else -H
  have hX : X ∈ Icc (fun _ => -2*H) (fun _ => 2*H) := by
    constructor <;> intro l <;> dsimp [X] <;> split <;> linarith
  have hn (j : ℕ) : 0 ≤ generationMass c b j := by unfold generationMass; positivity
  let z : Slot J (n+1) (Fin (10*N)) := ((X,fun _ => 0),fun _ _ => 0)
  have hz : z ∈ slotDomain J (n+1) (Fin (10*N)) H c b := by
    refine ⟨⟨hX,(fun _ => le_rfl),?_⟩,fun j => ⟨(fun _ => le_rfl),?_⟩⟩
    · simpa [z] using hn 0
    · simpa [z] using hn j.val
  let x : MeshInput N n J H c b := (W,⟨z,hz⟩)
  have hstart : (fun l => (F x).a.X l 0) = X := congrArg Prod.fst (hs x).initial
  have hmono : Monotone X := hstart ▸ (ho x).1
  let u : Fin (10*N) := ⟨0,by omega⟩
  let v : Fin (10*N) := ⟨1,by omega⟩
  have hd : tag 0 u ≠ tag 0 v := by
    intro e
    have he : ((0 : Fin (n+1)),u) = (0,v) := (hs x).distinct e
    have hv := congrArg (fun p : Fin (n+1) × Fin (10*N) => p.2.val) he
    exact zero_ne_one hv
  have hL : 2 ≤ L := by
    have hu := (tag 0 u).isLt
    have hv := (tag 0 v).isLt
    have hne : (tag 0 u).val ≠ (tag 0 v).val := fun h => hd (Fin.ext h)
    omega
  have h := hmono (show (⟨0,by omega⟩ : Fin L) ≤ ⟨1,by omega⟩ from by simp)
  have h' : H ≤ -H := by simpa [X] using h
  linarith

end Glass
