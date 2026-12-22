import Next.WaveRead

/-! §§8.1–8.3. Read the original wave formula wherever adjacent gaps hold. -/
noncomputable section
open Set Metric Real MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H γ c b r δ C K D : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {G : SourceField c b σ}
    (h : Solves γ H₀ hw (centreField γ H₀ φ G) u)
    (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hs : ∀ p, StrictVelocities H N n
      (actualRate hw.1 (sampled H₀ hw (centreField γ H₀ φ G)) p (u p)))
    (P : Branch c b σ → Allocation H N n) (p : Branch c b σ)
    (hf : count H N n * (meshWidth 0 N)^3 ≤ 1/16)

include hc hf in
theorem Solves.wave_motion :
    let F := h.read hφ hs P (fun z => extendedPath hH (gasPath γ H₀ φ (u z))) p
    (∀ᵐ t ∂volume.restrict (Icc 0 H), AdjacentGaps F.a H₀ (meshWidth 0 N) t) →
      WaveMotion γ F H₀ := by
  intro F had
  have hsh := h.shared hH hc hφ hs P p hf
  have hb : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ i,
      HasDerivAt (F.a.X i) (F.v t (la i)) t :=
    ae_all_iff.mpr (fun i => bandSpeed_deriv F.a F.d F.k (la i))
  have hoo : ∀ᵐ t ∂volume.restrict (Icc 0 H), t ∈ Ioo (0:ℝ) H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hoo,h.derivatives p,hb,had] with t ht hd hvel hgap
  intro l i
  have hx : F.v t (la i) = (actualRate hw.1
      (sampled H₀ hw (centreField γ H₀ φ G)) p (u p) t).1.1 i :=
    (hvel i).unique (aCenter_hasDerivAt i.val hd)
  have hti : t ∈ Icc 0 H := ⟨ht.1.le,ht.2.le⟩
  let w := meshWidth 0 N
  let Z := (u p 0).1.1
  let Y₀ := meshCenter N
  let S := principalSet H N n
  let Q := pattern H₀ w Z t
  have he : F.U t = gasPath γ H₀ φ (u p) t :=
    extendedPath_eq hH (gasPath γ H₀ φ (u p)) hti
  have hp : prior w Q (u p t).1.1 l = precedingWaves F.a H₀ w t l :=
    prior_eq_preceding hgap hc hw.1 hsh hti l
  have hq : sliceQ φ w Y₀ (u p t) = bandsQ F.a F.d F.k t := by
    funext j
    rcases j with (a|d)|k <;> rfl
  have hm : blockMass Q (fun j => (u p t).2.1 (la j)) l = waveMass F.a H₀ w t l :=
    (assembled_edges γ H₀ (h.lip p).choose_spec (h.acoustic (hs p)) hφ hw.1 (P p)
      (extendedPath hH (gasPath γ H₀ φ (u p))) t l).2.2
  have hh := leftVelocity_eq_of_pattern (l := l) (i := i.val)
    γ φ hc hw.1 Z Y₀ S t (u p t) i.property
  rw [hx,h.left_rate p ⟨ht.1.le,ht.2⟩,← hh]
  change leftVelocity γ H₀ φ w Z Y₀ S Q t (u p t) l = _
  unfold leftVelocity priorCost sliceSpeed waveReference
  rw [hm,hp,hq,he,acousticVelocity_eq,one_mul,one_mul]
  rfl

end Glass.LeafTable

