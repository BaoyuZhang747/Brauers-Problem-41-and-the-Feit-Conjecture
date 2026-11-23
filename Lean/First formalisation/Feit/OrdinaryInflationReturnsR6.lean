import Feit.OrdinaryInflationPacketsR6
import Feit.CyclicRestrictionPacketsR5
import Feit.IrrGaloisActions

/-! Actual coefficient returns and selftwist counts descend through inflation.
The only structural data are the actual commuting surjections. This permits
the Levi's return calculations to be used with ordinary induction through
the parabolic; no Harish--Chandra or marked-parameter premise is introduced. -/

noncomputable section
namespace Feit.OrdinaryInflationReturnsR6
open OrdinarySurjectiveInflationR6 OrdinaryInflationPacketsR6

variable {P L : Type} [Group P] [Group L] [Finite P] [Finite L]
  (f : P →* L) (hf : Function.Surjective f)

theorem inflate_galois (hP : BrauerRealisationInput P) (hL : BrauerRealisationInput L)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (rho : Irr L) :
    Irr.galoisConjugate hP sigma (inflate f hf rho) =
      inflate f hf (Irr.galoisConjugate hL sigma rho) := by
  apply Irr.ext
  intro p
  have he : (inflate f hf rho).closureValue p = rho.closureValue (f p) := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, inflate_apply]
  simp only [Irr.galoisConjugate_apply, inflate_apply, he]

variable (C : Subgroup P) (D : Subgroup L) [C.Normal] [D.Normal]
  (fC : C →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : C, (fC c : L) = f (c : P))

include fC hfC hsquare in
theorem restriction_eq_iff (rho psi : Irr L) :
    (inflate f hf rho : P → ℂ) ∘ C.subtype =
      (inflate f hf psi : P → ℂ) ∘ C.subtype ↔
    (rho : L → ℂ) ∘ D.subtype = (psi : L → ℂ) ∘ D.subtype := by
  constructor
  · intro he
    funext d
    obtain ⟨c, rfl⟩ := hfC d
    have hv := congrFun he c
    simp only [Function.comp_apply, inflate_apply] at hv
    change rho (fC c : L) = psi (fC c : L)
    rw [hsquare]
    exact hv
  · intro he
    funext c
    change inflate f hf rho (c : P) = inflate f hf psi (c : P)
    rw [inflate_apply, inflate_apply, ← hsquare]
    exact congrFun he (fC c)

theorem quotient_return_iff_restriction_eq {A : Type} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (rho tau : Irr A) :
    (∃ ell : A ⧸ N →* ℂˣ, tau = rho.twist (ell.comp (QuotientGroup.mk' N))) ↔
      (tau : A → ℂ) ∘ N.subtype = (rho : A → ℂ) ∘ N.subtype := by
  constructor
  · rintro ⟨ell, rfl⟩
    exact CharacterTwistRestrictionR3.irr_character_comp (QuotientGroup.mk' N) N.subtype
      (fun n => (QuotientGroup.eq_one_iff _).mpr n.property) ell rho
  · intro he
    exact CyclicRestrictionPacketsR5.exists_quotient_twist_of_restriction_eq N rho tau he.symm

variable [IsCyclic (P ⧸ C)] [IsCyclic (L ⧸ D)]

include fC hfC hsquare in
theorem quotient_return_iff (hP : BrauerRealisationInput P) (hL : BrauerRealisationInput L)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (rho : Irr L) :
    (∃ ell : P ⧸ C →* ℂˣ, Irr.galoisConjugate hP sigma (inflate f hf rho) =
      (inflate f hf rho).twist (ell.comp (QuotientGroup.mk' C))) ↔
    (∃ ell : L ⧸ D →* ℂˣ, Irr.galoisConjugate hL sigma rho =
      rho.twist (ell.comp (QuotientGroup.mk' D))) := by
  rw [quotient_return_iff_restriction_eq, quotient_return_iff_restriction_eq,
    inflate_galois f hf hP hL]
  exact restriction_eq_iff f hf C D fC hfC hsquare _ _

include fC hfC hsquare in
theorem selftwist_card (rho : Irr L) :
    Nat.card {ell : P ⧸ C →* ℂˣ //
      (inflate f hf rho).twist (ell.comp (QuotientGroup.mk' C)) = inflate f hf rho} =
    Nat.card {ell : L ⧸ D →* ℂˣ // rho.twist (ell.comp (QuotientGroup.mk' D)) = rho} := by
  rw [← CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card C,
    ← CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card D]
  exact Nat.card_congr (packetEquiv f hf C D fC hfC hsquare rho).symm

end Feit.OrdinaryInflationReturnsR6
