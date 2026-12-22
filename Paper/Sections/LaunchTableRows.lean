import Paper.Sections.LaunchTable
import Paper.Sections.LaunchRows
import Paper.Sections.FullRow

/-! §8.1. A single extended-grid label is shared by all source cells
which use it in one time step. Different steps use distinct labels. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace Glass

structure LaunchTable (H : ℝ) (N : ℕ) {κ : Type} (S : Finset κ) where
  grid : LaunchSlot H N ≃ {i : κ // i ∉ S}

namespace LaunchTable
variable {H : ℝ} {N : ℕ} {κ : Type} {S : Finset κ} {H₀ : ℝ → ℝ}
    (T : LaunchTable H N S)

def time (i : κ) : ℝ :=
  if h : i ∉ S then launchTime (T.grid.symm ⟨i,h⟩).1 else 0

def center (i : κ) : ℝ :=
  if h : i ∉ S then launchCenter N (T.grid.symm ⟨i,h⟩).2 else 0

theorem time_mem (hw : 0 < meshWidth 0 N) {i : κ} (hi : i ∉ S) :
    T.time i ∈ Ico (0:ℝ) H := by
  rw [time,dite_eq_left hi]
  exact launchTime_mem hw _

theorem spacing (hw : 0 < meshWidth 0 N) {i j : κ} (hi : i ∉ S) (hj : j ∉ S)
    (ht : T.time i = T.time j) (hne : i ≠ j) :
    meshWidth 0 N ≤ |T.center i - T.center j| := by
  rw [time,dite_eq_left hi,time,dite_eq_left hj] at ht
  rw [center,dite_eq_left hi,center,dite_eq_left hj]
  apply launchCenter_sep hw
  intro he
  exact hne (congrArg Subtype.val (T.grid.symm.injective
    (Prod.ext (launchTime_injective hw ht) he)))

def candidates (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (j : LaunchBatch H N) (u : Fin (10*N)) : Fin (launchSize (meshWidth 0 N)) ↪ κ where
  toFun i := T.grid (j,launchIndex hw u i)
  inj' := fun _ _ h => (launchIndex hw u).injective
    (congrArg Prod.snd (T.grid.injective (Subtype.ext h)))

theorem candidate_spec (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (j : LaunchBatch H N) (u : Fin (10*N)) (i : Fin (launchSize (meshWidth 0 N))) :
    T.candidates hw j u i ∉ S ∧ T.time (T.candidates hw j u i) = launchTime j ∧
    T.center (T.candidates hw j u i) = launchGrid (meshWidth 0 N) (meshCenter N u) i := by
  have hi := (T.grid (j,launchIndex hw u i)).property
  have he : T.candidates hw j u i = (T.grid (j,launchIndex hw u i)).val := rfl
  rw [he]
  refine ⟨hi,?_,?_⟩
  · rw [time,dite_eq_left hi,Subtype.coe_eta,Equiv.symm_apply_apply]
  · rw [center,dite_eq_left hi,Subtype.coe_eta,Equiv.symm_apply_apply,launchIndex_center]


def ofCard [Fintype κ] (h : Fintype.card κ = S.card + ⌈H/meshWidth 0 N⌉₊*(24*N)) :
    LaunchTable H N S where
  grid := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun i => i ∈ S),h]
    simp [LaunchSlot,LaunchBatch])

def weights (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (j : LaunchBatch H N) (u : Fin (10*N)) (Y : Fin (Fintype.card S) → ℝ) : κ → ℝ :=
  sendSplit (T.candidates hw j u)
    (launchWeight H₀ (meshWidth 0 N) (launchGrid (meshWidth 0 N) (meshCenter N u)) Y)

theorem fullSplit [Fintype κ] (hc : IsCutProfile H₀) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (j : LaunchBatch H N) (u : Fin (10*N)) (Y : Fin (Fintype.card S) → ℝ) :
    FullSplit (T.weights H₀ hw j u Y) :=
  launch_full hc hw.1 hr (meshCenter N u) Y (T.candidates hw j u)

theorem continuous_weights (hc : IsCutProfile H₀) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (j : LaunchBatch H N) (u : Fin (10*N)) :
    Continuous (T.weights H₀ hw j u) := by
  unfold weights sendSplit
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro k _
  exact ((continuous_apply k).comp (launchGrid_continuous hc hw.1 hr (meshCenter N u))).mul
    continuous_const

theorem weights_candidate (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (j : LaunchBatch H N) (u : Fin (10*N)) (Y : Fin (Fintype.card S) → ℝ)
    (i : Fin (launchSize (meshWidth 0 N))) :
    T.weights H₀ hw j u Y (T.candidates hw j u i) =
      launchWeight H₀ (meshWidth 0 N) (launchGrid (meshWidth 0 N) (meshCenter N u)) Y i := by
  rw [weights,sendSplit,Finset.sum_eq_single i]
  · simp [atomSplit]
  · intro k _ hk
    have hn : T.candidates hw j u k ≠ T.candidates hw j u i :=
      (T.candidates hw j u).injective.ne hk
    simp [atomSplit,hn]
  · simp

theorem weights_zero (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (j : LaunchBatch H N) (u : Fin (10*N)) (Y : Fin (Fintype.card S) → ℝ)
    (i : κ) (hi : i ∉ range (T.candidates hw j u)) : T.weights H₀ hw j u Y i = 0 := by
  unfold weights sendSplit
  apply Finset.sum_eq_zero
  intro k _
  have hn : T.candidates hw j u k ≠ i := fun h => hi ⟨k,h⟩
  simp [atomSplit,hn]

variable {L n : ℕ} {γ : ℝ} {ν : Type} {F : MeshRun (Fin L) κ ν N n H}

theorem stencil (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hX : ∀ i ∉ S, F.d.X i (T.time i) = T.center i) (r : Fin (Fintype.card S) ≃ ↥S)
    (j : LaunchBatch H N) (u : Fin (10*N)) :
    LaunchStencil F S H₀ T.time
      (T.weights H₀ hw j u (fun k => F.d.X (r k) (launchTime j))) := by
  refine ⟨launchTime j,meshCenter N u,T.candidates hw j u,r,?_,
    T.weights_candidate hw j u _,T.weights_zero hw j u _⟩
  intro i
  obtain ⟨hi,ht,he⟩ := T.candidate_spec hw j u i
  exact ⟨hi,ht,by rw [← ht,hX _ hi,he]⟩

theorem rows (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hX : ∀ i ∉ S, F.d.X i (T.time i) = T.center i) (r : Fin (Fintype.card S) ≃ ↥S)
    (hm : LaunchMotion γ F S T.time) (hz : ∀ i ∉ S, F.d.m i 0 = 0)
    (hwts : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      ∃ (j : LaunchBatch H N) (u : Fin (10*N)),
      (F.P t x).w = T.weights H₀ hw j u (fun k => F.d.X (r k) (launchTime j))) :
    LaunchRows γ F H₀ S := by
  refine ⟨T.time,hm,hz,?_,?_⟩
  · intro i hi j hj ht hne
    rw [hX _ hi,ht,hX _ hj]
    exact T.spacing hw.1 hi hj ht hne
  · filter_upwards [hwts] with t ht
    filter_upwards [ht] with x hx
    obtain ⟨j,u,he⟩ := hx
    rw [he]
    exact T.stencil hw hX r j u

end LaunchTable
end Glass
