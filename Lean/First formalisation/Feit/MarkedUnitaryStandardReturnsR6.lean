import Feit.MarkedUnitaryDomainReturnsR6
import Feit.MarkedUnitaryStandardPacketGeometryR6

/-! The same original canonical GU and marked Levi have derived selftwist
counts and coefficient returns in the literal standard GU coordinates.
Only the existing canonical formula/injectivity and Brauer inputs are used.
There is no HC multiplicity, return or covariance premise. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryStandardReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryLeviLinesR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6 OrdinaryDeterminantReturnCoordinatesR6
open CenteredStandardUnitaryGroupR3 StandardUnitaryDeterminantQuotientR3
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryStandardPacketGeometryR6

private theorem pullback_injective {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Function.Injective (VirtualFiberProduct.pullbackIrr e) := by
  intro rho tau he
  apply Irr.ext
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  simpa only [VirtualFiberProduct.pullbackIrr_apply] using
    congrArg (fun chi : Irr A => chi a) he

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

local instance finiteStandard (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteLevi (l v : ℕ) : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (hsepGU : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L) (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => Eq.symm (rank_balance L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam hdom)

theorem standard_label_twist (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    VirtualFiberProduct.pullbackIrr (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance)
      (unitaryFull h hb hJordan hGU F K L hquad e n
        (FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell (unitaryLabelsEquiv F L p psi n lam))) =
    (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (DeterminantTorusCharactersR5.determinantLine (determinantHom F K hquad (2*l+v))
        (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e) ell) := by
  rw [unitaryFull_twist]
  exact standard_twist h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom ell

theorem standard_galoisConjugate
    (hG : BrauerRealisationInput (standardGU F K hquad
      (2*(outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)+
        middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    VirtualFiberProduct.pullbackIrr (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance)
      (unitaryFull h hb hJordan hGU F K L hquad e n
        (FiniteTorusCyclotomicLabelsR6.unitaryLabels F L n sigma (unitaryLabelsEquiv F L p psi n lam))) =
    Irr.galoisConjugate hG sigma (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom) := by
  apply Irr.ext
  intro g
  have hc : (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).closureValue g =
      (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)).closureValue
        (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance g) := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe,standardCharacter,VirtualFiberProduct.pullbackIrr_apply]
  rw [VirtualFiberProduct.pullbackIrr_apply,Irr.galoisConjugate_apply,hc]
  exact unitaryFull_cyclotomic_apply h hb hJordan hGU F K L hquad e n sigma _ _

include hsepGL hsepGU hGL

theorem torus_return_iff
    (hG : BrauerRealisationInput (standardGU F K hquad
      (2*(outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)+
        middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (hLevi : BrauerRealisationInput (unitaryLevi F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    Irr.galoisConjugate hG sigma (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (DeterminantTorusCharactersR5.determinantLine (determinantHom F K hquad (2*l+v))
          (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e) ell) ↔
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist (leviLine F K L hquad e l v ell) := by
  rw [← standard_galoisConjugate,← standard_label_twist]
  rw [(pullback_injective (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance)).eq_iff]
  rw [(unitaryFull_injective h hb hJordan hGU F K L hquad e hsepGU n).eq_iff]
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [MarkedUnitaryCanonicalReturnsR6.levi_return_scalar_iff
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom]
  rw [← SourceScalarCyclotomicLabelsR6.unitaryLabelsEquiv_power,← unitaryLabelsEquiv_scalar]
  exact (unitaryLabelsEquiv F L p psi n).injective.eq_iff

theorem torus_selftwist_iff (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (DeterminantTorusCharactersR5.determinantLine (determinantHom F K hquad (2*l+v))
        (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e) ell) =
      standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom ↔
    (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (leviLine F K L hquad e l v ell) = leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom := by
  rw [← standard_label_twist]
  change VirtualFiberProduct.pullbackIrr (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance) _ =
    VirtualFiberProduct.pullbackIrr (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance) _ ↔ _
  rw [(pullback_injective (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance)).eq_iff]
  rw [(unitaryFull_injective h hb hJordan hGU F K L hquad e hsepGU n).eq_iff]
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [MarkedUnitaryCanonicalReturnsR6.levi_selftwist_scalar_iff
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom]
  rw [← unitaryLabelsEquiv_scalar]
  exact (unitaryLabelsEquiv F L p psi n).injective.eq_iff

theorem selftwist_card (hl : 0<outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) :
    Nat.card {ell : standardGU F K hquad (2*l+v) ⧸ MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v →* ℂˣ //
      (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v))) =
        standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom} =
    Nat.card {ell : unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v →* ℂˣ //
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (leviSpecial F K hquad l v))) =
        leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom} := by
  have hsurj : Function.Surjective (determinantHom F K hquad (2*l+v)) :=
    determinantHom_surjective F K hquad (2*l+v) (by omega)
  simp only [MarkedUnitaryStandardPacketGeometryR6.special]
  rw [quotient_selftwist_card (determinantHom F K hquad (2*l+v)) hsurj
    (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e)]
  change _ = Nat.card {ell : unitaryLevi F K hquad l v ⧸ (leviDet F K hquad l v).ker →* ℂˣ //
    (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (ell.comp (QuotientGroup.mk' (leviDet F K hquad l v).ker)) =
      leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom}
  rw [quotient_selftwist_card (leviDet F K hquad l v)
    (MarkedUnitaryDeterminantSurjectionR6.leviDet_surjective F K hquad l v hl)
    (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e)]
  apply Nat.card_congr
  exact (Equiv.refl (Characters (inverseFrobenius F L) 1 ℂ)).subtypeEquiv
    (fun ell => torus_selftwist_iff F K hquad h hb hJordan hGL hGU hsepGL hsepGU L e p psi n Lambda mu lam hdom ell)

theorem quotient_return_iff
    (hl : 0<outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
    (hG : BrauerRealisationInput (standardGU F K hquad
      (2*(outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)+
        middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (hLevi : BrauerRealisationInput (unitaryLevi F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∃ ell : standardGU F K hquad (2*l+v) ⧸ MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v →* ℂˣ,
      Irr.galoisConjugate hG sigma (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom) =
        (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
          (ell.comp (QuotientGroup.mk' (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v)))) ↔
    (∃ ell : unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v →* ℂˣ,
      Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
        (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
          (ell.comp (QuotientGroup.mk' (leviSpecial F K hquad l v)))) := by
  have hsurj : Function.Surjective (determinantHom F K hquad (2*l+v)) :=
    determinantHom_surjective F K hquad (2*l+v) (by omega)
  simp only [MarkedUnitaryStandardPacketGeometryR6.special]
  rw [exists_quotient_twist_iff (determinantHom F K hquad (2*l+v)) hsurj
    (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e)]
  change _ ↔ (∃ ell : unitaryLevi F K hquad l v ⧸ (leviDet F K hquad l v).ker →* ℂˣ,
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (leviDet F K hquad l v).ker)))
  rw [exists_quotient_twist_iff (leviDet F K hquad l v)
    (MarkedUnitaryDeterminantSurjectionR6.leviDet_surjective F K hquad l v hl)
    (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e)]
  exact exists_congr (fun ell => torus_return_iff F K hquad h hb hJordan hGL hGU hsepGL hsepGU L e p psi n Lambda mu lam hdom hG hLevi sigma ell)

end Feit.MarkedUnitaryStandardReturnsR6
