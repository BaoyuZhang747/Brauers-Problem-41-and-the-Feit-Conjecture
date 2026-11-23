import Feit.MarkedUnitaryCanonicalReturnsR6
import Feit.MarkedUnitaryPacketMatchingR6
import Feit.OrdinaryDeterminantReturnCoordinatesR6

/-! The actual original GU character in the marked hyperbolic coordinates
supplies the quotient selftwist count and coefficient-return equivalence
needed by the parabolic packet selector. The original n, psi, e and label
are retained. No HC coefficient, selftwist count or return input is assumed. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPacketReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryLeviLinesR6 MarkedUnitaryDeterminantR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6 OrdinaryDeterminantReturnCoordinatesR6
open CenteredStandardUnitaryGroupR3 StandardUnitaryDeterminantQuotientR3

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

def rankEquiv {a b : ℕ} (hab : a=b) : standardGU F K hquad a ≃* standardGU F K hquad b := by
  subst b
  exact MulEquiv.refl _

theorem rankEquiv_det {a b : ℕ} (hab : a=b) (g : standardGU F K hquad a) :
    determinantHom F K hquad b (rankEquiv F K hquad hab g) = determinantHom F K hquad a g := by
  subst b
  rfl

def ambientEquiv (l v n : ℕ) (heq : 2*l+v=n) : hyperbolicGU F K hquad l v ≃* standardGU F K hquad n :=
  (standardEquiv F K hquad l v).trans (rankEquiv F K hquad heq)

theorem ambientEquiv_det (l v n : ℕ) (heq : 2*l+v=n) (g : hyperbolicGU F K hquad l v) :
    determinantHom F K hquad n (ambientEquiv F K hquad l v n heq g) = ambientDet F K hquad l v g := by
  rw [ambientEquiv,MulEquiv.trans_apply,rankEquiv_det]
  rfl

local instance finiteAmbient (l v : ℕ) : Finite (hyperbolicGU F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteLevi (l v : ℕ) : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteStandard (n : ℕ) : Finite (standardGU F K hquad n) := by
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

def ambientCharacter : Irr (hyperbolicGU F K hquad l v) :=
  VirtualFiberProduct.pullbackIrr (ambientEquiv F K hquad l v n balance)
    (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam))

theorem ambient_twist (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    VirtualFiberProduct.pullbackIrr (ambientEquiv F K hquad l v n balance)
      (unitaryFull h hb hJordan hGU F K L hquad e n
        (FiniteTorusDeterminantLabelsR5.unitaryLabels F L n ell (unitaryLabelsEquiv F L p psi n lam))) =
    (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom).twist
      (DeterminantTorusCharactersR5.determinantLine (ambientDet F K hquad l v)
        (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e) ell) := by
  apply Irr.ext
  intro g
  rw [VirtualFiberProduct.pullbackIrr_apply,unitaryFull_twist,Irr.twist_apply,Irr.twist_apply,
    ambientCharacter,VirtualFiberProduct.pullbackIrr_apply]
  change (ell (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (determinantHom F K hquad n (ambientEquiv F K hquad l v n balance g))) : ℂ) * _ =
    (ell (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e (ambientDet F K hquad l v g)) : ℂ) * _
  rw [ambientEquiv_det]

theorem ambient_galoisConjugate
    (hG : BrauerRealisationInput (hyperbolicGU F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    VirtualFiberProduct.pullbackIrr (ambientEquiv F K hquad l v n balance)
      (unitaryFull h hb hJordan hGU F K L hquad e n
        (FiniteTorusCyclotomicLabelsR6.unitaryLabels F L n sigma (unitaryLabelsEquiv F L p psi n lam))) =
    Irr.galoisConjugate hG sigma (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom) := by
  apply Irr.ext
  intro g
  have hc : (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom).closureValue g =
      (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)).closureValue
        (ambientEquiv F K hquad l v n balance g) := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe,ambientCharacter,VirtualFiberProduct.pullbackIrr_apply]
  rw [VirtualFiberProduct.pullbackIrr_apply,Irr.galoisConjugate_apply,hc]
  exact unitaryFull_cyclotomic_apply h hb hJordan hGU F K L hquad e n sigma _ _

include hsepGL hsepGU hGL

theorem torus_return_iff
    (hG : BrauerRealisationInput (hyperbolicGU F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (hLevi : BrauerRealisationInput (unitaryLevi F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    Irr.galoisConjugate hG sigma (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom) =
      (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom).twist
        (DeterminantTorusCharactersR5.determinantLine (ambientDet F K hquad l v)
          (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e) ell) ↔
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist (leviLine F K L hquad e l v ell) := by
  rw [← ambient_galoisConjugate,← ambient_twist]
  rw [(pullback_injective (ambientEquiv F K hquad l v n balance)).eq_iff]
  rw [(unitaryFull_injective h hb hJordan hGU F K L hquad e hsepGU n).eq_iff]
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [MarkedUnitaryCanonicalReturnsR6.levi_return_scalar_iff
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom]
  rw [← SourceScalarCyclotomicLabelsR6.unitaryLabelsEquiv_power,← unitaryLabelsEquiv_scalar]
  exact (unitaryLabelsEquiv F L p psi n).injective.eq_iff

theorem torus_selftwist_iff (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom).twist
      (DeterminantTorusCharactersR5.determinantLine (ambientDet F K hquad l v)
        (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e) ell) =
      ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom ↔
    (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (leviLine F K L hquad e l v ell) = leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom := by
  rw [← ambient_twist]
  change VirtualFiberProduct.pullbackIrr (ambientEquiv F K hquad l v n balance) _ =
    VirtualFiberProduct.pullbackIrr (ambientEquiv F K hquad l v n balance) _ ↔ _
  rw [(pullback_injective (ambientEquiv F K hquad l v n balance)).eq_iff]
  rw [(unitaryFull_injective h hb hJordan hGU F K L hquad e hsepGU n).eq_iff]
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [MarkedUnitaryCanonicalReturnsR6.levi_selftwist_scalar_iff
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom]
  rw [← unitaryLabelsEquiv_scalar]
  exact (unitaryLabelsEquiv F L p psi n).injective.eq_iff

theorem selftwist_card (hl : 0<outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) :
    Nat.card {ell : hyperbolicGU F K hquad l v ⧸ special F K hquad l v →* ℂˣ //
      (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (special F K hquad l v))) =
        ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom} =
    Nat.card {ell : unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v →* ℂˣ //
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (leviSpecial F K hquad l v))) =
        leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom} := by
  have hsurj : Function.Surjective (ambientDet F K hquad l v) := by
    intro x
    obtain ⟨g,hg⟩ := MarkedUnitaryDeterminantSurjectionR6.leviDet_surjective F K hquad l v hl x
    exact ⟨leviInclusion F K hquad l v g,hg⟩
  simp only [special]
  rw [quotient_selftwist_card (ambientDet F K hquad l v) hsurj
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
    (hG : BrauerRealisationInput (hyperbolicGU F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (hLevi : BrauerRealisationInput (unitaryLevi F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∃ ell : hyperbolicGU F K hquad l v ⧸ special F K hquad l v →* ℂˣ,
      Irr.galoisConjugate hG sigma (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom) =
        (ambientCharacter F K hquad h hb hJordan hGU L e p psi n Lambda mu lam hdom).twist
          (ell.comp (QuotientGroup.mk' (special F K hquad l v)))) ↔
    (∃ ell : unitaryLevi F K hquad l v ⧸ leviSpecial F K hquad l v →* ℂˣ,
      Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
        (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
          (ell.comp (QuotientGroup.mk' (leviSpecial F K hquad l v)))) := by
  have hsurj : Function.Surjective (ambientDet F K hquad l v) := by
    intro x
    obtain ⟨g,hg⟩ := MarkedUnitaryDeterminantSurjectionR6.leviDet_surjective F K hquad l v hl x
    exact ⟨leviInclusion F K hquad l v g,hg⟩
  simp only [special]
  rw [exists_quotient_twist_iff (ambientDet F K hquad l v) hsurj
    (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e)]
  change _ ↔ (∃ ell : unitaryLevi F K hquad l v ⧸ (leviDet F K hquad l v).ker →* ℂˣ,
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (leviDet F K hquad l v).ker)))
  rw [exists_quotient_twist_iff (leviDet F K hquad l v)
    (MarkedUnitaryDeterminantSurjectionR6.leviDet_surjective F K hquad l v hl)
    (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e)]
  exact exists_congr (fun ell => torus_return_iff F K hquad h hb hJordan hGL hGU hsepGL hsepGU L e p psi n Lambda mu lam hdom hG hLevi sigma ell)

end Feit.MarkedUnitaryPacketReturnsR6
