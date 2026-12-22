import Next.TiltStrip

/-! §6.2. Exclude a first loss of the speed bound by ordering points
according to the intercept of the upper edge of the truncated strip. -/
open Set Filter
open scoped Topology
namespace Glass.Tilt

theorem strip_first {t T d r k : ℝ} {f : Plane → ℝ} (hr : 0 < r) (hd : r < d) (hk : k < r)
    (hc : ContinuousOn f (strip 1 1 t T d r))
    (h₀ : ∀ p ∈ strip 1 1 t T d r, t-d*(p.1-1) = p.2 → f p < r)
    (h : ∀ u ≤ T, (∀ p ∈ strip 1 1 t u d r, f p < r) →
      ∀ p ∈ strip 1 1 t u d r, f p < k) :
    ∀ p ∈ strip 1 1 t T d r, f p < r := by
  intro z hz
  by_contra! hbad
  let B := strip 1 1 t T d r ∩ f ⁻¹' Ici r
  have hK := strip_compact 1 1 t T hr hd
  have hB : IsCompact B := hK.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  let F := fun p : Plane => p.2 + r*(p.1-1)
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨p,⟨hp,hp'⟩,hmin⟩ := hB.exists_isMinOn ⟨z,hz,hbad⟩ hF.continuousOn
  change r ≤ f p at hp'
  have ht : t-d*(p.1-1) < p.2 := lt_of_le_of_ne hp.2.1
    (fun he => hp'.not_gt (h₀ p hp he))
  have hT : F p ≤ T := (le_sub_iff_add_le).mp hp.2.2
  have hlt (u : ℝ) (hu : u < F p) : ∀ q ∈ strip 1 1 t u d r, f q < k := by
    have hu' := hu.le.trans hT
    apply h u hu'
    intro q hq
    have hq' : q ∈ strip 1 1 t T d r :=
      ⟨hq.1,hq.2.1,hq.2.2.trans (sub_le_sub hu' le_rfl)⟩
    have hqF : F q ≤ u := (le_sub_iff_add_le).mp hq.2.2
    exact lt_of_not_ge fun hb => hu.not_ge ((hmin (show q ∈ B from ⟨hq',hb⟩)).trans hqF)
  have hev : ∀ᶠ s in 𝓝[<] p.2, t-d*(p.1-1) < s ∧ s < p.2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht), self_mem_nhdsWithin]
      with s hs hs' using ⟨hs,hs'⟩
  have hline : Tendsto (fun s => (p.1,s)) (𝓝[<] p.2) (𝓝[strip 1 1 t T d r] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    · exact hev.mono fun s hs => ⟨hp.1,hs.1.le,hs.2.le.trans hp.2.2⟩
  have hpk : f p ≤ k := by
    apply le_of_tendsto ((hc p hp).tendsto.comp hline)
    filter_upwards [hev] with s hs
    exact (hlt (s+r*(p.1-1)) (by unfold F; linarith only [hs.2]) (p.1,s)
      ⟨hp.1,hs.1.le,by simp⟩).le
  exact hk.not_ge (hp'.trans hpk)

end Glass.Tilt
