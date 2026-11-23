import Feit.MarkedLinearCanonicalReturnsR6
import Feit.MarkedLinearStandardProjectionR6
import Feit.MarkedLinearPacketMatchingR6
import Feit.OrdinaryDeterminantReturnCoordinatesR6

/-! The exact original marked GL character, pulled to the actual block
coordinates, supplies the quotient selftwist count and coefficient-return
equivalence required by the actual parabolic packet matching theorem.
No HC multiplicity, selftwist-count or return compatibility is assumed. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedLinearPacketReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearStandardProjectionR6
open MarkedLinearLeviCharactersR6 MarkedLinearLeviActionFactorsR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6
open OrdinaryDeterminantReturnCoordinatesR6

private theorem pullback_injective {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Function.Injective (VirtualFiberProduct.pullbackIrr e) := by
  intro rho tau he
  apply Irr.ext
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  simpa only [VirtualFiberProduct.pullbackIrr_apply] using
    congrArg (fun chi : Irr A => chi a) he

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => (rank_balance L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam hdom).symm

def ambientCharacter : Irr (ambient F l v) :=
  VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n balance)
    (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam))

theorem ambient_twist (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n balance)
      (linearFull h hb hJordan hGL F L n
        (FiniteTorusDeterminantLabelsR5.linearLabels F L n ell (linearLabelsEquiv F L p psi n lam))) =
    (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
      (DeterminantTorusCharactersR5.linearLine F L (Index l v) ell) := by
  apply Irr.ext
  intro g
  rw [VirtualFiberProduct.pullbackIrr_apply, linearFull_twist, Irr.twist_apply,
    Irr.twist_apply, ambientCharacter, VirtualFiberProduct.pullbackIrr_apply]
  change (ell (DeterminantScalarTorusR5.linearUnitsEquiv F L
      (Matrix.GeneralLinearGroup.det (ambientEquiv F l v n balance g))) : ℂ) * _ =
    (ell (DeterminantScalarTorusR5.linearUnitsEquiv F L (Matrix.GeneralLinearGroup.det g)) : ℂ) * _
  rw [ambientEquiv_det]

theorem ambient_galoisConjugate
    (hG : BrauerRealisationInput (ambient F
      (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n balance)
      (linearFull h hb hJordan hGL F L n
        (FiniteTorusCyclotomicLabelsR6.linearLabels F L n sigma (linearLabelsEquiv F L p psi n lam))) =
    Irr.galoisConjugate hG sigma (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) := by
  apply Irr.ext
  intro g
  have hc : (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).closureValue g =
      (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)).closureValue
        (ambientEquiv F l v n balance g) := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, ambientCharacter, VirtualFiberProduct.pullbackIrr_apply]
  rw [VirtualFiberProduct.pullbackIrr_apply, Irr.galoisConjugate_apply, hc]
  exact linearFull_cyclotomic_apply h hb hJordan hGL F L n sigma _ _

include hsep

theorem torus_return_iff
    (hG : BrauerRealisationInput (ambient F
      (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (hLevi : BrauerRealisationInput (levi F
      (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    Irr.galoisConjugate hG sigma (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
      (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
        (DeterminantTorusCharactersR5.linearLine F L (Index l v) ell) ↔
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist (leviLine F L l v ell) := by
  rw [← ambient_galoisConjugate, ← ambient_twist]
  rw [(pullback_injective (ambientEquiv F l v n balance)).eq_iff]
  rw [(linearFull_injective h hb hJordan hGL F L hsep n).eq_iff]
  obtain ⟨c, rfl⟩ := (linearPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [MarkedLinearCanonicalReturnsR6.levi_return_scalar_iff
    h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom]
  rw [← SourceScalarCyclotomicLabelsR6.linearLabelsEquiv_power, ← linearLabelsEquiv_scalar]
  exact (linearLabelsEquiv F L p psi n).injective.eq_iff

theorem torus_selftwist_iff (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
      (DeterminantTorusCharactersR5.linearLine F L (Index l v) ell) =
      ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom ↔
    (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist (leviLine F L l v ell) =
      leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom := by
  rw [← ambient_twist]
  change VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n balance) _ =
    VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n balance) _ ↔ _
  rw [(pullback_injective (ambientEquiv F l v n balance)).eq_iff]
  rw [(linearFull_injective h hb hJordan hGL F L hsep n).eq_iff]
  obtain ⟨c, rfl⟩ := (linearPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [MarkedLinearCanonicalReturnsR6.levi_selftwist_scalar_iff
    h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom]
  rw [← linearLabelsEquiv_scalar]
  exact (linearLabelsEquiv F L p psi n).injective.eq_iff

theorem selftwist_card (hl : 0 < outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam) :
    Nat.card {ell : ambient F l v ⧸ MarkedLinearPacketMatchingR6.special F l v →* ℂˣ //
      (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedLinearPacketMatchingR6.special F l v))) =
        ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom} =
    Nat.card {ell : levi F l v ⧸ MarkedLinearInflationPacketsR6.leviSpecial F l v →* ℂˣ //
      (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedLinearInflationPacketsR6.leviSpecial F l v))) =
        leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom} := by
  have hsurj : Function.Surjective (Matrix.GeneralLinearGroup.det : ambient F l v →* Fˣ) := by
    intro u
    exact ⟨MarkedLinearParabolicDeterminantR6.outsideUnit F l v hl u,
      MarkedLinearParabolicDeterminantR6.outsideUnit_det F l v hl u⟩
  rw [quotient_selftwist_card Matrix.GeneralLinearGroup.det hsurj
    (DeterminantScalarTorusR5.linearUnitsEquiv F L)]
  change _ = Nat.card {ell : levi F l v ⧸ (MarkedLinearParabolicDeterminantR6.leviDet F l v).ker →* ℂˣ //
    (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
      (ell.comp (QuotientGroup.mk' (MarkedLinearParabolicDeterminantR6.leviDet F l v).ker)) =
      leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom}
  rw [quotient_selftwist_card (MarkedLinearParabolicDeterminantR6.leviDet F l v)
    (MarkedLinearParabolicDeterminantR6.leviDet_surjective F l v hl)
    (DeterminantScalarTorusR5.linearUnitsEquiv F L)]
  apply Nat.card_congr
  exact (Equiv.refl (Characters (scalarFrobenius F L) 1 ℂ)).subtypeEquiv
    (fun ell => torus_selftwist_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom ell)

theorem quotient_return_iff
    (hl : 0 < outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
    (hG : BrauerRealisationInput (ambient F
      (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (hLevi : BrauerRealisationInput (levi F
      (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∃ ell : ambient F l v ⧸ MarkedLinearPacketMatchingR6.special F l v →* ℂˣ,
      Irr.galoisConjugate hG sigma (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
        (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
          (ell.comp (QuotientGroup.mk' (MarkedLinearPacketMatchingR6.special F l v)))) ↔
    (∃ ell : levi F l v ⧸ MarkedLinearInflationPacketsR6.leviSpecial F l v →* ℂˣ,
      Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
        (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
          (ell.comp (QuotientGroup.mk' (MarkedLinearInflationPacketsR6.leviSpecial F l v)))) := by
  have hsurj : Function.Surjective (Matrix.GeneralLinearGroup.det : ambient F l v →* Fˣ) := by
    intro u
    exact ⟨MarkedLinearParabolicDeterminantR6.outsideUnit F l v hl u,
      MarkedLinearParabolicDeterminantR6.outsideUnit_det F l v hl u⟩
  rw [exists_quotient_twist_iff Matrix.GeneralLinearGroup.det hsurj
    (DeterminantScalarTorusR5.linearUnitsEquiv F L)]
  change _ ↔ (∃ ell : levi F l v ⧸ (MarkedLinearParabolicDeterminantR6.leviDet F l v).ker →* ℂˣ,
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedLinearParabolicDeterminantR6.leviDet F l v).ker)))
  rw [exists_quotient_twist_iff (MarkedLinearParabolicDeterminantR6.leviDet F l v)
    (MarkedLinearParabolicDeterminantR6.leviDet_surjective F l v hl)
    (DeterminantScalarTorusR5.linearUnitsEquiv F L)]
  exact exists_congr (fun ell => torus_return_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom hG hLevi sigma ell)

end Feit.MarkedLinearPacketReturnsR6
