import Feit.CarterSplitRootCarrierR14

/-! The original fixed-vector definition of cuspidality is invariant under
an actual equivalence of the SAME Levi representations. This applies to the
lower restriction of one whole-source coefficient realization. -/
noncomputable section
namespace Feit.CarterCuspidalEquivalenceR16
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) {d e : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (τ : Representation ℂ (C.levi J) (Fin e → ℂ))

theorem cuspidal_of_equiv (E : Representation.Equiv ρ τ)
    (hcusp : Cuspidal C J ρ) : Cuspidal C J τ := by
  intro K hK v hv
  have hfixed : ∀ u : (C.radical b K).subgroupOf (C.levi J),
      ρ u.val (E.symm v) = E.symm v := by
    intro u
    have h := LinearMap.congr_fun (E.symm.toIntertwiningMap.isIntertwining' u.val) v
    change E.symm (τ u.val v) = ρ u.val (E.symm v) at h
    rw [hv u] at h
    exact h.symm
  have hz := hcusp K hK (E.symm v) hfixed
  apply E.symm.injective
  simpa only [Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap, map_zero] using hz

theorem cuspidal_iff (E : Representation.Equiv ρ τ) :
    Cuspidal C J ρ ↔ Cuspidal C J τ :=
  ⟨cuspidal_of_equiv C J ρ τ E, cuspidal_of_equiv C J τ ρ E.symm⟩

end Feit.CarterCuspidalEquivalenceR16
