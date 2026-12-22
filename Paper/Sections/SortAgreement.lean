import Paper.Sections.SortedStep

/-! §§8.4–9.2. On a tie, compare the trial data at the original labels.
The d speed band makes each moving hit unique. Endpoint balances determine
the compensator update even before the trial is a fixed point. -/
noncomputable section
open Set MeasureTheory
open scoped Classical Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} {e : DyadicLabel N n ↪ κ}

theorem permute_symm_apply {ι α : Type} (J : Finset ι) (σ : Equiv.Perm ι)
    (z : Slot (preSlots J σ) n α) :
    (permute J σ).symm z = ((z.1.1 ∘ σ.symm, z.1.2 ∘ (payIndex J σ).symm),z.2) := by
  apply (permute J σ).injective
  rw [Homeomorph.apply_symm_apply,permute_apply]
  simp [Function.comp_def]

theorem d_strictAnti (d : TrialBand κ .d H) (i : κ) :
    StrictAntiOn (d.X i) (Icc 0 H) := by
  intro s hs t ht hst
  have hz : LipschitzOnWith 0 (fun _ : ℝ => (0:ℝ)) (Icc 0 H) :=
    (LipschitzWith.const _).lipschitzOnWith
  have h : (1:ℝ)/2*(t-s) ≤ (0-d.X i t) - (0-d.X i s) := by
    refine secant_of_ae_speed hz (d.lip i) ?_ s hs t ht hst.le
    filter_upwards [d.speed i] with u hu
    obtain ⟨v,hv,hd⟩ := hu
    exact ⟨0,v,hasDerivAt_const u 0,hd,by linarith only [show v ≤ -1/2 from hv.2]⟩
  linarith only [hst,h]

theorem Timed.unique {D E : κ → ℝ → ℝ} {τ υ : Fin (count H N n) → ℝ}
    (ht : Timed e D τ) (hu : Timed e E υ)
    (hd : ∀ a, EqOn (D (e a)) (E (e a)) (Icc 0 H))
    (hm : ∀ a, StrictAntiOn (D (e a)) (Icc 0 H)) : τ = υ := by
  funext l
  obtain ⟨⟨j,u⟩|⟨u,j⟩,rfl⟩ := (index H N n).surjective l
  · change τ (tag H N n j u) = υ (tag H N n j u)
    apply (hm (DyadicLabel.ofCell j u)).injOn (ht.time _) (hu.time _)
    exact (ht.meet j u).trans ((hd (DyadicLabel.ofCell j u)
      (hu.time (tag H N n j u))).trans (hu.meet j u)).symm
  · exact (ht.batch u j).trans (hu.batch u j).symm

structure SortedTiming (e : DyadicLabel N n ↪ κ) (σ : Order H N n)
    (F : Run H N n κ) : Prop where
  timed : Timed e F.d.X (F.τ ∘ σ.symm)
  sites : ∀ l, F.y (σ.symm l) = site H N n l

variable [Fintype κ]

structure SameData (e : DyadicLabel N n ↪ κ) (σ ρ : Order H N n)
    (F G : Run H N n κ) : Prop where
  path : F.U = G.U
  left : ∀ l, EqOn (F.a.X (σ.symm l)) (G.a.X (ρ.symm l)) (Icc 0 H)
  right : ∀ a, EqOn (F.d.X (e a)) (G.d.X (e a)) (Icc 0 H)
  start : ∀ l ∈ slots H N n, F.a.m (σ.symm l) 0 = G.a.m (ρ.symm l) 0
  finish : ∀ l ∈ slots H N n, F.a.signedMass (spaceRate F.P ∘ la) (σ.symm l) H =
    G.a.signedMass (spaceRate G.P ∘ la) (ρ.symm l) H
  weights : F.W = G.W

theorem SameData.step_eq {σ ρ : Order H N n} {F G : Run H N n κ} {h B : ℝ}
    (ha : SameData e σ ρ F G) (hH : 0 ≤ H)
    (ht : SortedTiming e σ F) (hu : SortedTiming e ρ G)
    (hf : BookTrial F.a F.d F.k F.P h B) (hg : BookTrial G.a G.d G.k G.P h B) :
    step c b σ F = step c b ρ G := by
  have he := ht.timed.unique hu.timed ha.right (fun a => d_strictAnti F.d (e a))
  rw [step,step,permute_symm_apply,permute_symm_apply]
  refine Prod.ext (Prod.ext (funext fun l => ?_) (funext fun j => ?_)) ?_
  · change hitUpdate (F.a.X (σ.symm l)) (F.τ (σ.symm l)) (F.y (σ.symm l)) =
      hitUpdate (G.a.X (ρ.symm l)) (G.τ (ρ.symm l)) (G.y (ρ.symm l))
    have he' : F.τ (σ.symm l) = G.τ (ρ.symm l) := congrFun he l
    have hm : F.τ (σ.symm l) ∈ Icc 0 H := ht.timed.time l
    rw [hitUpdate,hitUpdate,ht.sites,hu.sites,ha.left l (left_mem_Icc.mpr hH),ha.left l hm,he']
  · change compUpdate F.P H (σ.symm j.val) = compUpdate G.P H (ρ.symm j.val)
    rw [hf.comp_eq hH,hg.comp_eq hH,ha.start j j.property,ha.finish j j.property]
  · exact congrArg (fun W => targetUpdate W c b) ha.weights

theorem agrees_of_data (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} {e : DyadicLabel N n ↪ κ}
      (F : SortedFamily H c b N n κ),
      (∀ σ x, (F σ x).Valid γ (reference γ) c b) →
      (∀ σ x, SortedTiming e σ (F σ x)) →
      (∀ σ ρ x (h : x ∈ chamber σ) (k : x ∈ chamber ρ),
        SameData e σ ρ (F σ ⟨x,h⟩) (F ρ ⟨x,k⟩)) → Agrees F := by
  obtain ⟨η,B,hη,_,ht⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min 1 (η/11),by positivity,?_⟩
  intro b hb c hc κ _ N n e F hv htime hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  have book (σ) (x) : BookTrial (F σ x).a (F σ x).d (F σ x).k (F σ x).P
      (stateMatrix γ (reference γ) 0 0) B := by
    have h := hv σ x
    obtain ⟨hd,_⟩ := MeasurableRows.data _ _ _ h.rows h.ba h.bd h.bk
    have h₀ := (h.init.bounds ⟨hb.1.le,h₁⟩ hc.2).2
    norm_num at h₀
    exact (ht (11*b) ⟨by linarith [hb.1],by linarith⟩ h.motion hd h.eq h₀).1
  intro σ ρ x h k
  have ha := hs σ ρ x h k
  exact ⟨ha.step_eq hH (htime σ _) (htime ρ _) (book σ _) (book ρ _),ha.path⟩

end Glass.LeafTable
