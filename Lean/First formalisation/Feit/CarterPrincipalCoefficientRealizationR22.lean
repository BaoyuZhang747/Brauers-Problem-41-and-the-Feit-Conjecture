import Feit.SemilinearCommutantRealizationR22
import Feit.CarterPrincipalCoefficientCorrectedR21
import Feit.CarterPrincipalCoefficientFamilyR21

/-! The original principal-line realization constructs its coefficient target.
The generator family is the already defined transported family. The original
corrected unit transports to the corrected operator of the same Xi and z,
with Xi's coefficient restriction derived by the existing theorem. -/

noncomputable section
open scoped TensorProduct
namespace Feit.CarterPrincipalCoefficientRealizationR22
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13 PrincipalLineCoefficientTransportR21
open CarterPrincipalCoefficientCorrectedR21

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (J : Finset I) (hJ : J ⊆ b.support)
  (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)

local notation "π" => LeviSplit.projection (LeviGeometry.full hgeo b J hJ)
local notation "R₁" => coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation lam) π)
local notation "R₂" => coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) π)
local notation "V₁" => coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation lam) π)
local notation "V₂" => coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) π)
local notation "E" => coindEquiv (Subgroup.subtype (C.parabolic b J)) π lam σ

/-- No target realization is supplied: both the target and its inverse are constructed. -/
def targetRealization (H : Type*) [Semiring H] [Algebra ℚ H]
    (α : ℂ ⊗[ℚ] H ≃ₐ[ℂ] IntertwiningMap R₁ R₁) :
    ℂ ⊗[ℚ] H ≃ₐ[ℂ] IntertwiningMap R₂ R₂ :=
  SemilinearCommutantRealizationR22.realization R₁ R₂ σ E
    (coindEquiv_right (Subgroup.subtype (C.parabolic b J)) π lam σ) H α

theorem target_rationalAction (H : Type*) [Semiring H] [Algebra ℚ H]
    (α : ℂ ⊗[ℚ] H ≃ₐ[ℂ] IntertwiningMap R₁ R₁) (a : H) (x : V₁) :
    E (RationalHeckeSemilinearR2.rationalAction R₁ α a x) =
      RationalHeckeSemilinearR2.rationalAction R₂
        (targetRealization C hgeo J hJ lam σ H α) a (E x) :=
  SemilinearCommutantRealizationR22.rationalAction_transport R₁ R₂ σ E
    (coindEquiv_right (Subgroup.subtype (C.parabolic b J)) π lam σ) H α a x

/-- The original generator identity implies the target identity for the same transported family. -/
theorem target_generator (T : Finset (X ⧸ C.rootSpan J))
    (M : CoxeterMatrix T) (param : T → ℚ)
    (α : ℂ ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℂ]
      IntertwiningMap R₁ R₁) (A : T → IntertwiningMap R₁ R₁)
    (hgen : ∀ i, RationalHeckeSemilinearR2.rationalAction R₁ α
      (CoxeterHeckePresentationR2.generator ℚ M param i) = (A i).toLinearMap)
    (i : T) :
    RationalHeckeSemilinearR2.rationalAction R₂
        (targetRealization C hgeo J hJ lam σ _ α)
        (CoxeterHeckePresentationR2.generator ℚ M param i) =
      (CarterPrincipalCoefficientFamilyR21.transportedFamily C hgeo J hJ lam σ T A i).toLinearMap := by
  apply LinearMap.ext
  intro y
  have h := target_rationalAction C hgeo J hJ lam σ _ α
    (CoxeterHeckePresentationR2.generator ℚ M param i) ((E).symm y)
  rw [hgen i, (E).apply_symm_apply] at h
  exact h.symm

def targetUnit (Q : (Module.End ℂ V₁)ˣ) : (Module.End ℂ V₂)ˣ :=
  Units.map ((E).conjRingEquiv.toMonoidHom) Q

theorem targetUnit_period (Q : (Module.End ℂ V₁)ˣ) (r : ℕ) (hQ : Q ^ r = 1) :
    targetUnit C hgeo J hJ lam σ Q ^ r = 1 := by
  change Units.map ((E).conjRingEquiv.toMonoidHom) Q ^ r = 1
  rw [← map_pow, hQ, map_one]

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u J = J)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (C.representative u) l) =
      linearCharacterRepresentation lam l)

/-- The target corrected operator is identified from the original Q value, not assumed. -/
theorem targetUnit_corrected (z : ℚ) (Q : (Module.End ℂ V₁)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo
      F J hJ u hu (linearCharacterRepresentation lam) Xi hext z) :
    (targetUnit C hgeo J hJ lam σ Q).val =
      CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ u hu
        (linearCharacterRepresentation (coefficientLine lam σ))
        (coefficientExtension F.phi (C.levi J) (C.representative u) σ Xi)
        (coefficientExtension_restrict F.phi (C.levi J) (C.representative u) σ Xi lam hext) z := by
  apply LinearMap.ext
  intro y
  change E (Q.val ((E).symm y)) = _
  have hsource := congrArg (fun B : Module.End ℂ V₁ => E (B ((E).symm y))) hQ
  have htarget := corrected_transport C hBN hroot hgeo F J hJ u hu lam σ Xi hext z ((E).symm y)
  exact (hsource.trans htarget).trans
    (congrArg (fun v : V₂ =>
      CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ u hu
        (linearCharacterRepresentation (coefficientLine lam σ))
        (coefficientExtension F.phi (C.levi J) (C.representative u) σ Xi)
        (coefficientExtension_restrict F.phi (C.levi J) (C.representative u) σ Xi lam hext) z v)
      ((E).apply_symm_apply y))

end Feit.CarterPrincipalCoefficientRealizationR22
