import Paper.Sections.GroupCorrection
import Paper.Sections.EntryBound
import Paper.Sections.MeshStationary

/-! §9.1. Cell costs on the mesh, with the moving cutoff supplied by
the principal d trajectory and the masses and gaps of the a band. -/
open Set MeasureTheory
namespace Glass

variable {L N : ℕ} {H : ℝ} {H₀ φ : ℝ → ℝ}

theorem bandCost_continuous (a : TrialBand (Fin L) .a H)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (w y : ℝ) :
    ContinuousOn (bandCost a H₀ φ w y) (Icc 0 H) := by
  have cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 H)) :
      ContinuousOn (fun z : Unit × ℝ => f z.2) (univ ×ˢ Icc 0 H) :=
    hf.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  let g := orderedGap (fun i => a.X i 0)
  have h := cell_density_continuous (m := fun _ : Unit => fun s i => a.m i s)
    (X := fun _ => fun s i => a.X i s) (p := fun _ => cutArray H₀ w g) y w
    (fun i => cont (a.cont i)) (fun i => cont (a.lip i).continuousOn)
    (fun i j => (cut_deriv_joint (g := fun _ : Unit => g) hc
      (fun _ _ => continuous_const) w i j).continuousOn) hφ.smooth.continuous
  exact h.comp (f := fun s => ((),s)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ hs => ⟨mem_univ _,hs⟩)

theorem bandCost_nonneg (a : TrialBand (Fin L) .a H)
    (hφ : IsLeafKernel φ) (w y : ℝ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    0 ≤ bandCost a H₀ φ w y t := by
  unfold bandCost cellCostDensity
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (a.pos i t ht)
      (a.pos j t ht)) (abs_nonneg _)) (hφ.nonneg _)
  exact le_rfl

theorem meshCenter_separated (hN : 0 < N) (i k : Fin (10*N)) (hi : i ≠ k) :
    meshWidth 0 N ≤ |meshCenter N i - meshCenter N k| := by
  have hdiff : (1 : ℝ) ≤ |(i.val : ℝ) - k.val| := by
    have hn : (i.val : ℤ) - k.val ≠ 0 := by omega
    have h₀ : (1 : ℤ) ≤ |(i.val : ℤ) - k.val| := by have := abs_pos.mpr hn; omega
    exact_mod_cast h₀
  unfold meshCenter meshEdge
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← sub_mul,abs_mul,
    abs_of_pos (mesh_width_pos 0 hN)]
  exact le_mul_of_one_le_left (mesh_width_pos 0 hN).le hdiff

private theorem bandCost_pass {κ : Type} (d : TrialBand κ .d H)
    (hH : 512 ≤ H) {w y : ℝ} (hw : w ∈ Ioc (0:ℝ) 1) (i : κ)
    (hit : ∃ τ ∈ Icc 0 H, |τ-H/2| ≤ 200 ∧ d.X i τ = y) :
    StrictAntiOn (d.X i) (Icc 0 H) ∧ y-w ∈ Icc (d.X i H) (d.X i 0) := by
  have hz : LipschitzOnWith 0 (fun _ : ℝ => (0:ℝ)) (Icc 0 H) :=
    (LipschitzWith.const _).lipschitzOnWith
  have h (s t : ℝ) (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      (1:ℝ)/2*(t-s) ≤ (0-d.X i t) - (0-d.X i s) := by
    refine secant_of_ae_speed hz (d.lip i) ?_ s hs t ht hst
    filter_upwards [d.speed i] with u hu
    obtain ⟨v,hv,hd⟩ := hu
    exact ⟨0,v,hasDerivAt_const u 0,hd,by linarith only [show v ≤ -1/2 from hv.2]⟩
  constructor
  · intro s hs t ht hst
    linarith only [hst,h s t hs ht hst.le]
  obtain ⟨τ,hτ,hb,hy⟩ := hit
  have h₀ := hτ.1.trans hτ.2
  constructor
  · linarith only [h τ H hτ (right_mem_Icc.mpr h₀) hτ.2,hy,(abs_le.mp hb).2,hH,hw.2]
  · linarith only [h 0 τ (left_mem_Icc.mpr h₀) hτ hτ.1,hτ.1,hy,hw.1]

theorem bandCost_mesh (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : ℝ} {N L : ℕ} {κ G : Type} [Fintype G] [DecidableEq G],
    512 ≤ H → 0 < N → ∀ (j : ℕ) (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H)
      (i : Fin (10*N) → κ) (g : Fin L → G) (B : Fin L → ℝ),
    (∀ l, 0 ≤ B l) →
    (∀ u, ∃ τ ∈ Icc 0 H, |τ-H/2| ≤ 200 ∧ d.X (i u) τ = meshCenter N u) →
    (∀ u t, t ∈ chargeTimes j H (meshCenter N u) (meshWidth 0 N) (d.X (i u)) → ∀ l m,
      samplePair H₀ φ (meshWidth 0 N) (orderedGap (fun r => a.X r 0))
        a.X a.m (meshCenter N u) t l m ≠ 0 →
        g l = g m ∧ a.m l t ≤ B l ∧ a.m m t ≤ B m) →
    (∑ u, cellCost j H (meshCenter N u) (meshWidth 0 N) (fun _ : Unit => d.X (i u))
      (fun _ => bandCost a H₀ φ (meshWidth 0 N) (meshCenter N u)) ()) ≤
      C * ∑ u, (entryMass g B u)^2 := by
  obtain ⟨C,hC,he⟩ := entry_cost hc hφ
  refine ⟨C,hC,?_⟩
  intro H N L κ G _ _ hH hN j a d i g B hB hit hactive
  have hw := mesh_width_pos 0 hN
  have hw' : meshWidth 0 N ≤ 1 := by
    have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    unfold meshWidth
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hp := fun u => bandCost_pass d hH ⟨hw,hw'⟩ (i u) (hit u)
  refine he _ hw hw' H (by linarith) j (meshCenter N) (meshCenter_separated hN)
    (fun t l => a.X l t) (fun t l => a.m l t) (orderedGap (fun r => a.X r 0))
    g B (fun u => d.X (i u)) (fun l => cell_lipschitz (a.lip l) (a.speed l))
    hB a.cont (fun u => (d.lip (i u)).continuousOn) (fun u => (hp u).1)
    (fun u => (hp u).2) ?_
  intro u t ht l m hpair
  obtain ⟨hg,hl,hm⟩ := hactive u t ht l m hpair
  have ht' : t ∈ Icc 0 H := by
    unfold chargeTimes at ht
    split at ht
    · exact ht
    · exact ht.1
  exact ⟨hg,⟨a.pos l t ht',hl⟩,a.pos m t ht',hm⟩

end Glass
