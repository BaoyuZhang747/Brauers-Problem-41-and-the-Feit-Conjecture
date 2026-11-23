import Feit.CarterOriginalCorrectedPeriodR16
import Feit.PrincipalLineCoefficientAverageR21

/-! Coefficient transport of the actual corrected geometric operator. The
original cyclic-lift extension is transported directly, so its restriction
to the coefficient-transformed principal line is proved. The same rational
normalization is retained; no second finite model or target operator is chosen.
This does not identify a coefficient automorphism with a geometric field power. -/

noncomputable section
namespace Feit.CarterPrincipalCoefficientCorrectedR21
open PrincipalLineCoefficientTransportR21 PrincipalLineCoefficientAverageR21
open CoinducedSemilinearReturnR13 CyclicLiftSourceTransportR14
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

section Source
variable {G : Type*} [Group G] [Fintype G]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (σ : ℂ ≃+* ℂ)
  (Xi : Representation ℂ (CyclicLiftQuotientR14.carrier phi L n) (Fin 1 → ℂ))

def coefficientExtension :
    Representation ℂ (CyclicLiftQuotientR14.carrier phi L n) (Fin 1 → ℂ) :=
  (coordinateSemilinear σ).conjRingEquiv.toMonoidHom.comp Xi

theorem coefficientExtension_apply
    (a : CyclicLiftQuotientR14.carrier phi L n) (v : Fin 1 → ℂ) :
    coefficientExtension phi L n σ Xi a v =
      coordinateSemilinear σ (Xi a ((coordinateSemilinear σ).symm v)) := rfl

theorem coefficientExtension_restrict (lam : L →* ℂˣ)
    (hext : ∀ l : L, Xi (lowerHom phi L n l) = linearCharacterRepresentation lam l)
    (l : L) :
    coefficientExtension phi L n σ Xi (lowerHom phi L n l) =
      linearCharacterRepresentation (coefficientLine lam σ) l := by
  apply LinearMap.ext
  intro v
  rw [coefficientExtension_apply, hext]
  have h := coordinate_intertwines (MonoidHom.id L) lam σ l
    ((coordinateSemilinear σ).symm v)
  simpa only [MonoidHom.comp_id, LinearEquiv.apply_symm_apply] using h

theorem sourceUnit_coefficient :
    sourceUnit phi L n (coefficientExtension phi L n σ Xi) =
      conjugateUnit σ (sourceUnit phi L n Xi) := by
  apply Units.ext
  rfl

theorem rationalTheta_source_transport (U : Subgroup G) (s : ℚ) (f : G → Fin 1 → ℂ) :
    pointwise σ (coordinateSemilinear σ)
        (CarterThetaCoefficientReturnR14.rationalTheta (K := ℂ) U n s
          (RadicalSemilinearReturnR13.transport phi (sourceUnit phi L n Xi).val f)) =
      CarterThetaCoefficientReturnR14.rationalTheta (K := ℂ) U n s
        (RadicalSemilinearReturnR13.transport phi
          (sourceUnit phi L n (coefficientExtension phi L n σ Xi)).val
          (pointwise σ (coordinateSemilinear σ) f)) := by
  rw [CarterThetaCoefficientReturnR14.pointwise_rationalTheta]
  apply congrArg (CarterThetaCoefficientReturnR14.rationalTheta (K := ℂ) U n s)
  funext x
  change coordinateSemilinear σ ((sourceUnit phi L n Xi).val (f (phi.symm x))) =
    coordinateSemilinear σ ((sourceUnit phi L n Xi).val
      ((coordinateSemilinear σ).symm (coordinateSemilinear σ (f (phi.symm x)))))
  rw [LinearEquiv.symm_apply_apply]
end Source

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J)

theorem corrected_value (rho : Representation ℂ (C.levi J) (Fin 1 → ℂ))
    (Xi : Representation ℂ
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin 1 → ℂ))
    (hext : ∀ l : C.levi J,
      Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
    (z : ℚ) (f : standardInducedSpace C (CarterOffGammaRawReverseR15.standardGeometry C hgeo) J hJ rho) :
    (CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ u hu rho Xi hext z f).val =
      CarterThetaCoefficientReturnR14.rationalTheta (K := ℂ) (C.radical b J) (C.representative u)
        (z ^ C.coxeter.length u)
        (RadicalSemilinearReturnR13.transport F.phi
          (sourceUnit F.phi (C.levi J) (C.representative u) Xi).val f.val) := by
  exact LinearMap.congr_fun (CyclicLiftCarterFormulaR14.source_formula F.phi
    (C.levi J) (C.radical b J) (C.representative u) Xi (z ^ C.coxeter.length u)) f.val

variable (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (C.representative u) l) =
    linearCharacterRepresentation lam l)

local notation "E" => PrincipalLineCoefficientTransportR21.coindEquiv
  (Subgroup.subtype (C.parabolic b J)) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)) lam σ

/-- The source extension, field action, Weyl representative and rational scale
are exactly the originals on both sides of coefficient transport. -/
theorem corrected_transport (z : ℚ)
    (f : standardInducedSpace C (CarterOffGammaRawReverseR15.standardGeometry C hgeo) J hJ (linearCharacterRepresentation lam)) :
    E (CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ u hu
        (linearCharacterRepresentation lam) Xi hext z f) =
      CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ u hu
        (linearCharacterRepresentation (coefficientLine lam σ))
        (coefficientExtension F.phi (C.levi J) (C.representative u) σ Xi)
        (coefficientExtension_restrict F.phi (C.levi J) (C.representative u) σ Xi lam hext)
        z (E f) := by
  apply Subtype.ext
  change pointwise σ (coordinateSemilinear σ)
    (CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ u hu
      (linearCharacterRepresentation lam) Xi hext z f).val = _
  have hsource := corrected_value C hBN hroot hgeo F J hJ u hu
    (linearCharacterRepresentation lam) Xi hext z f
  have htarget := corrected_value C hBN hroot hgeo F J hJ u hu
    (linearCharacterRepresentation (coefficientLine lam σ))
    (coefficientExtension F.phi (C.levi J) (C.representative u) σ Xi)
    (coefficientExtension_restrict F.phi (C.levi J) (C.representative u) σ Xi lam hext)
    z (E f)
  exact (congrArg (pointwise σ (coordinateSemilinear σ)) hsource).trans
    ((rationalTheta_source_transport F.phi (C.levi J) (C.representative u) σ Xi
      (C.radical b J) (z ^ C.coxeter.length u) f.val).trans htarget.symm)

end Feit.CarterPrincipalCoefficientCorrectedR21
