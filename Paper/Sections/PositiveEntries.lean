import Paper.Sections.InsideControl
import Paper.Sections.InsideRates
import Paper.Sections.EntryInequality

/-! §9.1. Discharge the inequality used in the hierarchy.
Only the actual trial rows and the geometric separation enter the proof. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Classical Topology
namespace Glass

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem positive_entries (hg : 1 < γ) (hH : 0 ≤ H)
    (hp : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → RealCosts F H₀ φ i w →
      SharedSpeed F.a H₀ (meshWidth 0 N) → PrincipalTable F i S →
      InsideRows γ F tag i H₀ →
      (∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
        (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t) →
      EntryInequality A c b F H₀ S := by
  obtain ⟨ε,K,hε,hK,hr⟩ := inside_rates hg hH
  obtain ⟨δ,C,hδ,hC,hctrl⟩ := inside_control (φ := φ) hg hH hp K hK
  obtain ⟨η,hη,hred⟩ := entry_reduction hg hH hp hφ
  refine ⟨min ε (min δ η),C+5,by positivity,by positivity,?_⟩
  intro b hb c hc n
  obtain ⟨hbε,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hbδ,hbη⟩ := le_min_iff.mp hb'
  filter_upwards [eventually_gt_atTop 0,hred b ⟨hb.1,hbη⟩ c hc n] with N hN hsolve
  intro κ ν _ _ L J tag F W z r i y O w S _ hv ha hi hz hw hs ht hu hsep j _
  let V := bandsMass F.a F.d F.k 0
  let E := entrySquare (fun u : S => F.d.X u) F.a H₀ (meshWidth 0 N) j.val
  let M := generationMass c b j.val
  have hV := hb.1.trans_le (ha.volume hN hH)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb₀ := hb.1
  have hM : 0 ≤ M := by unfold M generationMass; positivity
  have hrate := hr b ⟨hb.1,hbε⟩ c hc hN hv ha hi hz ht hp hu hsep j
  have hmoney := hctrl b ⟨hb.1,hbδ⟩ c hc (S := S) hN hv ha hi hz hs j (by
    filter_upwards [hrate] with t hrows
    filter_upwards [hrows] with x hrow
    exact fun l hl d => (hrow l hl d).2)
  have hest : √E ≤ C*(V^3*E+M)+5*M :=
    (hsolve hv ha hi hz hw hs ht hsep j).trans (add_le_add hmoney le_rfl)
  change ∃ e, e ≤ (C+5)*M ∧ √E ≤ (C+5)*M+(C+5)*V^3*(√E)^2+e
  refine ⟨0,by positivity,?_⟩
  rw [sq_sqrt hE]
  have hv' : 0 < V := hV
  linarith only [hest,show 0 ≤ V^3*E by positivity]

end Glass
