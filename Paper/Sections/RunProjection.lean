import Paper.Sections.PaidRadius
import Paper.Sections.ProjectionPassed

/-! §9.2. The only last-generation charge has cost O(V M_n²)
with n indexing the final assigned generation from zero. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


theorem run_projection (hg : 1 < γ) (hH : 512 ≤ H) (G C : ℝ) (hC : 0 < C) :
    ∃ ε c₁ : ℝ, 0 < ε ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
      {J : Finset ι} {tag : CellTag ι N n} {F : MeshRun ι κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ} {w : ℕ → Fin (10*N) → ℝ}
      {f : Fin (10*N) → ℝ → ℝ} {D : Fin (10*N) → ι → ℝ → ℝ → GasMatrix},
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → ShareBound G c b F w →
      (∀ t ∈ Icc 0 H, ∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) →
      (∀ u l, Measurable (fun z : ℝ × ℝ => paidRadius γ F r u l z.1 z.2)) →
      (∀ u l, Measurable (fun z : ℝ × ℝ => ‖D u l z.1 z.2‖)) →
      (∀ u, ContinuousOn (f u) (Icc 0 H)) →
      (∀ u, ∀ j : Fin (n+1), w (j.val+1) u = cellCost j.val H (meshCenter N u)
        (meshWidth 0 N) (fun _ : Unit => F.d.X (i j u)) (fun _ => f u) ()) →
      (∀ u, ∀ x ∈ meshCell 0 N u.val, ∀ t ∈ Ioo 0 H, ∀ l,
        ‖D u l t x‖ ≤ C*F.a.labelDensity t x l*f u t) →
      (∑ u, ∫ t in Ioo 0 H, ∫ x in meshCell 0 N u.val,
        projectionTotal (paidRadius γ F r u) (D u) t x) ≤
        C*4*G*(11*b)*(generationMass c b n)^2 := by
  have h₀ : 0 ≤ H := by linarith
  obtain ⟨ε,c₁,hε,hc₁,hc₁',hr⟩ := paid_radius hg hH G C hC
  obtain ⟨η,_,_,hη,_,_,hu⟩ := refined hg (show reference γ 1 = 0 from rfl) h₀
  refine ⟨min ε (min 1 (η/11)),c₁,by positivity,hc₁,hc₁',?_⟩
  intro b hb c hc ι κ ν _ _ _ N n J tag F W z r i y O φ w f D hN hv ha hi hz hs hvel hm hd hf hw hd'
  obtain ⟨hbε,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb'
  have hinit := (hv.init.bounds ⟨hb.1.le,hb₁⟩ (hc.2.trans hc₁')).2
  norm_num at hinit
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  have hmax := (hu (11*b) ⟨by linarith only [hb.1],by linarith only [hbη]⟩
    hv.motion data hv.eq hinit).1
  have hEnd := right_mem_Icc.mpr h₀
  have hmass : F.a.total H ≤ 2*(11*b) := by
    unfold bandsMass at hmax
    linarith [F.d.nonneg_total hEnd,F.k.nonneg_total hEnd]
  let Y := fun u j (_ : Unit) => if h : j < n+1 then F.d.X (i ⟨j,h⟩ u) else fun _ => 0
  refine projection_passed (n := n+1) (Y := Y) (F := fun u _ => f u) (z := ())
    (y := meshCenter N) (W := fun u j => w j u) F.a hN (by omega) h₀ hmass hC.le
    (hs.nonneg _ le_rfl) (hs.total n le_rfl) (fun _ _ _ _ => by unfold paidRadius; positivity)
    hm hd hf ?_ hd' ?_
  · intro u j hj
    simpa only [Y,dite_eq_left hj] using hw u ⟨j,hj⟩
  intro u x hx t ht l _ j _ hj hpass
  have ht' := Ioo_subset_Icc_self ht
  exact hr b ⟨hb.1,hbε⟩ c hc hN hv ha hi hz hs ⟨j,hj⟩ u t ht'
    (by simpa only [Y,dite_eq_left hj] using hpass) x hx l (hvel t ht' l)

end Glass
