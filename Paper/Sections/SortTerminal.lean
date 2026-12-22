import Paper.Sections.SortedRaw

/-! (7.6), §8.5. Recover the signed balance on the whole slab by integrating
the actual rate of an original label. Only the payer's share of the kd row
matters. Truncation is used solely for the transported mass. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass.LeafTable

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ]

theorem rate_a_of_rows {ι ν : Type} [Fintype ι] [Fintype ν] {P Q : CrossingBook ι κ ν}
    {i j : ι} (had : ∀ d, P.ad i d = Q.ad j d) (hak : ∀ r, P.ak i r = Q.ak j r)
    (hkd : ∀ r d, (if P.payer r = i then -P.kd r d else 0) =
      (if Q.payer r = j then -Q.kd r d else 0)) :
    P.rate (la i) = Q.rate (la j) := by
  rw [P.rate_a,Q.rate_a]
  unfold CrossingBook.gain CrossingBook.charge
  simp_rw [had,hak,hkd]

variable {e : DyadicLabel N n ↪ κ} {σ ρ : Order H N n} {F G : Run H N n κ}
  {x : Domain H c b N n} {h : x ∈ chamber σ} {k : x ∈ chamber ρ}

theorem signed_of_rate
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    {l : Fin (count H N n)}
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      spaceRate F.P (la (σ.symm l)) t = spaceRate G.P (la (ρ.symm l)) t) :
    EqOn (F.a.signedMass (spaceRate F.P ∘ la) (σ.symm l))
      (G.a.signedMass (spaceRate G.P ∘ la) (ρ.symm l)) (Icc 0 H) := by
  intro t ht
  have h₀ : F.a.m (σ.symm l) 0 = G.a.m (ρ.symm l) 0 := by
    rw [hf.left,hg.left,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [TrialBand.signedMass,TrialBand.signedMass,h₀,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  exact congrArg (_ + ·) (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hr))

theorem terminal_of_rate (hH : 0 ≤ H)
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    (hr : ∀ l ∈ slots H N n, ∀ᵐ t ∂volume.restrict (Icc 0 H),
      spaceRate F.P (la (σ.symm l)) t = spaceRate G.P (la (ρ.symm l)) t) :
    ∀ l ∈ slots H N n, F.a.signedMass (spaceRate F.P ∘ la) (σ.symm l) H =
      G.a.signedMass (spaceRate G.P ∘ la) (ρ.symm l) H :=
  fun l hl => signed_of_rate hf hg (hr l hl) (right_mem_Icc.mpr hH)

theorem terminal_of_deriv (hH : 0 ≤ H)
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    (hr : ∀ l ∈ slots H N n, ∀ᵐ t ∂volume.restrict (Icc 0 H),
      deriv (F.a.signedMass (spaceRate F.P ∘ la) (σ.symm l)) t =
        deriv (G.a.signedMass (spaceRate G.P ∘ la) (ρ.symm l)) t) :
    ∀ l ∈ slots H N n, F.a.signedMass (spaceRate F.P ∘ la) (σ.symm l) H =
      G.a.signedMass (spaceRate G.P ∘ la) (ρ.symm l) H := by
  apply terminal_of_rate hH hf hg
  intro l hl
  filter_upwards [hr l hl,(F.a.signed_balance hf.ba hH (σ.symm l)).2.2.2,
    (G.a.signed_balance hg.ba hH (ρ.symm l)).2.2.2] with t he ha hb
  exact ha.symm.trans (he.trans hb)

theorem spaceRate_of_local {l : Fin (count H N n)}
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ y,
      (F.P t y).rate (la (σ.symm l)) = (G.P t y).rate (la (ρ.symm l))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      spaceRate F.P (la (σ.symm l)) t = spaceRate G.P (la (ρ.symm l)) t :=
  hr.mono fun _ he => integral_congr_ae he

theorem terminal_of_local (hH : 0 ≤ H)
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    (hr : ∀ l ∈ slots H N n, ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ y,
      (F.P t y).rate (la (σ.symm l)) = (G.P t y).rate (la (ρ.symm l))) :
    ∀ l ∈ slots H N n, F.a.signedMass (spaceRate F.P ∘ la) (σ.symm l) H =
      G.a.signedMass (spaceRate G.P ∘ la) (ρ.symm l) H :=
  terminal_of_rate hH hf hg fun l hl => spaceRate_of_local (hr l hl)

theorem mass_of_local
    (hf : Raw γ e σ F (⟨x,h⟩ : Branch c b σ)) (hg : Raw γ e ρ G (⟨x,k⟩ : Branch c b ρ))
    (hr : ∀ l, ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ y,
      (F.P t y).rate (la (σ.symm l)) = (G.P t y).rate (la (ρ.symm l))) :
    ∀ l, EqOn (F.a.m (σ.symm l)) (G.a.m (ρ.symm l)) (Icc 0 H) := by
  intro l t ht
  have hH := ht.1.trans ht.2
  rw [(F.a.signed_balance hf.ba hH (σ.symm l)).2.2.1 t ht,
    (G.a.signed_balance hg.ba hH (ρ.symm l)).2.2.1 t ht,
    signed_of_rate hf hg (spaceRate_of_local (hr l)) ht]

end Glass.LeafTable
