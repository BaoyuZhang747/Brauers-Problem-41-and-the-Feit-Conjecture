import Feit.DeterminantTorusCharactersR5

/-! Exact quotient-line and scalar-torus coordinates for actual determinant
returns and selftwists. Only an actual surjective determinant and an actual
scalar group equivalence are used. -/

noncomputable section
namespace Feit.OrdinaryDeterminantReturnCoordinatesR6
variable {G A T : Type} [Group G] [Group A] [Group T] [Finite G]
  (delta : G →* A) (hsurj : Function.Surjective delta) (e : A ≃* T)

include hsurj

theorem exists_quotient_twist_iff (rho tau : Irr G) :
    (∃ ell : G ⧸ delta.ker →* ℂˣ,
      tau = rho.twist (ell.comp (QuotientGroup.mk' delta.ker))) ↔
    (∃ ell : T →* ℂˣ,
      tau = rho.twist (DeterminantTorusCharactersR5.determinantLine delta e ell)) := by
  let q := (DeterminantRestrictionCountsR4.quotientEquiv delta hsurj).trans e
  constructor
  · rintro ⟨ell, he⟩
    refine ⟨ell.comp q.symm.toMonoidHom, ?_⟩
    have hline : DeterminantTorusCharactersR5.determinantLine delta e
        (ell.comp q.symm.toMonoidHom) = ell.comp (QuotientGroup.mk' delta.ker) := by
      apply MonoidHom.ext
      intro g
      change ell (q.symm (e (delta g))) = ell (QuotientGroup.mk' delta.ker g)
      have hq : q (QuotientGroup.mk' delta.ker g) = e (delta g) := rfl
      rw [← hq, MulEquiv.symm_apply_apply]
    rwa [hline]
  · rintro ⟨ell, he⟩
    exact ⟨ell.comp q.toMonoidHom, he⟩

theorem quotient_selftwist_card (rho : Irr G) :
    Nat.card {ell : G ⧸ delta.ker →* ℂˣ //
      rho.twist (ell.comp (QuotientGroup.mk' delta.ker)) = rho} =
    Nat.card {ell : T →* ℂˣ //
      rho.twist (DeterminantTorusCharactersR5.determinantLine delta e ell) = rho} :=
  Nat.card_congr ((DeterminantRestrictionCountsR4.selftwistsEquiv delta hsurj rho).trans
    (DeterminantTorusCharactersR5.selftwistsEquiv delta e rho).symm)

end Feit.OrdinaryDeterminantReturnCoordinatesR6
