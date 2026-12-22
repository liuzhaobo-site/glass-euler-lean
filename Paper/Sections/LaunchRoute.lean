import Paper.Sections.LaunchTableRows
import Paper.Sections.LeafTable

/-! §§8.1, 8.5. A single step assigns all its positive ordinary weights
to the current launch window and charges one compensating label per cell. -/
noncomputable section
open Set Real
open scoped Classical
namespace Glass.LaunchTable

variable {H t x : ℝ} {N n : ℕ} {κ : Type} {S : Finset κ} (T : LaunchTable H N S)
    {F : MeshRun (Fin (LeafTable.count H N n)) κ (Fin (10*N)) N n H}
    {P : CrossingBook (Fin (LeafTable.count H N n)) κ (Fin (10*N))}
    {τ y : Fin (LeafTable.count H N n) → ℝ} {H₀ : ℝ → ℝ} {Y : Fin (Fintype.card S) → ℝ}

theorem assignedAt (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hX : ∀ i ∉ S, F.d.X i (T.time i) = T.center i)
    (j : LaunchBatch H N) (u : Fin (10*N))
    (ht : t ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N))
    (hdest : P.dest = u) (hcell : ¬ Silent P → x ∈ meshCell 0 N u.val)
    (hpayer : ∀ r, P.payer r = LeafTable.comp H N n (r,j))
    (hτ : ∀ r, τ (LeafTable.comp H N n (r,j)) = launchTime j)
    (hy : ∀ r, y (LeafTable.comp H N n (r,j)) = meshCenter N r - 2*√(meshWidth 0 N))
    (hwts : P.w = T.weights H₀ hw j u Y) :
    AssignedAt F.d P (meshCenter N) (LeafTable.slots H N n) (meshWidth 0 N) t x τ y := by
  have hj : launchTime j ∈ Icc 0 H := Ico_subset_Icc_self (launchTime_mem hw.1 j)
  constructor
  · intro ha
    have hN : 0 < N := by have := u.isLt; omega
    have h := meshCenter_mem hN u
    have hx := abs_le.mp ((meshCenter_half N u).mp (hcell ha))
    constructor <;> linarith only [h.1,h.2,hx.1,hx.2,hw.2]
  · intro ha
    rw [hdest]
    exact (meshCenter_half N u).mp (hcell ha)
  · intro _ i hi
    rw [hwts] at hi
    have hi' : i ∈ range (T.candidates hw j u) := by
      by_contra hz
      exact hi.ne' (T.weights_zero hw j u Y i hz)
    obtain ⟨k,rfl⟩ := hi'
    obtain ⟨hk,hk',he⟩ := T.candidate_spec hw j u k
    refine ⟨launchTime j,hj,ht,?_⟩
    rw [hdest,← hk',hX _ hk,he]
    exact ((launchGrid_complete hw.1 _ _).mp ⟨k,rfl⟩).2
  · intro _ r
    rw [hpayer,hτ,hy]
    exact ⟨LeafTable.comp_mem H N n _,ht,hj,rfl⟩

end Glass.LaunchTable
