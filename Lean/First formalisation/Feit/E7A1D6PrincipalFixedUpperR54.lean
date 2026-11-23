import Feit.CarterConnectedCentreFixedPairR28
import Feit.CyclicLiftLeviProjectionR25
import Feit.LinearCharacters

/-! The principal A1D6 source is the original rational line. Its extension
is constructed with value one on the field generator. One R28 call selects
Xhat before any coefficient automorphism; uniqueness forces its common line
to be one. The internal Borel inflation is not the manuscript Tdelta lower
carrier. Actual principal occurrence/rationality and all84 population remain
internal original applications of the precise published inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrincipalFixedUpperR54
open Representation
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lower lift)
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftRestrictionR15 (lowerEquiv)
open CyclicLiftInflatedSourceR14 (lowerAction lowerHom_conjugate)

def complexLine {M : Type*} [Group M] (theta : M →* ℚˣ) : M →* ℂˣ :=
  (Units.map (algebraMap ℚ ℂ).toMonoidHom).comp theta

theorem exists_rational_source_extension {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (L : Subgroup G) (hL : L.map phi.toMonoidHom = L)
    (theta : L →* ℚˣ)
    (hinv : ∀ l, theta (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = theta l) :
    ∃ thetaHat : carrier phi L 1 →* ℚˣ,
      (∀ l, thetaHat (lowerHom phi L 1 l) = theta l) ∧
      thetaHat (generator phi L 1) = 1 := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  let H := (lower phi L).subgroupOf (carrier phi L 1)
  let a := generator phi L 1
  let e := lowerEquiv phi L 1
  let D : H →* ℚˣ := theta.comp e.symm.toMonoidHom
  have hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤ :=
    CyclicLiftLeviProjectionR25.quotient_generator phi L hL
  have hconj : D.comp (conjugationAction H a).toMonoidHom =
      (MulAut.conj (1 : ℚˣ)).toMonoidHom.comp D := by
    apply MonoidHom.ext
    intro m
    obtain ⟨l, rfl⟩ := e.surjective m
    have he : conjugationAction H a (e l) =
        e (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
      apply Subtype.ext
      exact lowerHom_conjugate phi L 1 hL (Subgroup.one_mem _) l
    change theta (e.symm (conjugationAction H a (e l))) =
      1 * theta (e.symm (e l)) * 1⁻¹
    rw [he, e.symm_apply_apply, e.symm_apply_apply, one_mul, inv_one, mul_one]
    exact hinv l
  have hpe : CyclicQuotientActionExtension.powerElement H a = 1 := by
    apply Subtype.ext
    change a ^ orderOf (QuotientGroup.mk' H a) = 1
    rw [CyclicLiftQuotientR14.generator_order phi L 1 hL (Subgroup.one_mem _)
      (orderOf phi) rfl (map_one phi) (by simpa only [one_pow] using L.one_mem)]
    rw [CyclicLiftSourceTransportR14.generator_power phi L 1 (orderOf phi) rfl
      (map_one phi) (by simpa only [one_pow] using L.one_mem)]
    have he : (⟨(1 : G) ^ orderOf phi, by simpa only [one_pow] using L.one_mem⟩ : L) = 1 := by
      apply Subtype.ext
      exact one_pow _
    rw [he, map_one]
  have hp : (1 : ℚˣ) ^ orderOf (QuotientGroup.mk' H a) =
      D (CyclicQuotientActionExtension.powerElement H a) := by
    rw [hpe, map_one, one_pow]
  let thetaHat := CyclicQuotientActionExtension.extend H a D 1 hconj hgen hp
  refine ⟨thetaHat, ?_, CyclicQuotientActionExtension.extend_generator H a D 1 hconj hgen hp⟩
  intro l
  have he := CyclicQuotientActionExtension.extend_subgroup H a D 1 hconj hgen hp (e l)
  change thetaHat (lowerHom phi L 1 l) = theta (e.symm (e l)) at he
  simpa only [e.symm_apply_apply] using he

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (theta : C.levi J →* ℚˣ)
  (hcusp : Cuspidal C J (linearCharacterRepresentation (complexLine theta)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP in
/- One rational source extension is chosen before the unique fixed-pair
upper; no rational upper or trivial-return witness is a raw input. -/
theorem exists_principal_fixed_upper
    (hinv : ∀ l, theta (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
      (Subgroup.one_mem _) l) = theta l)
    (chi : Irr G) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C (geo) J hJ (linearCharacterRepresentation (complexLine theta)))).character
      (chi : G → ℂ) ≠ 0) :
    ∃ thetaHat : carrier F.phi (C.levi J) 1 →* ℚˣ,
      (∀ l, thetaHat (lowerHom F.phi (C.levi J) 1 l) = theta l) ∧
      thetaHat (generator F.phi (C.levi J) 1) = 1 ∧
      ∃ Xhat : Irr (Ambient F.phi),
        (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
        (∀ a : Subgroup.zpowers F.phi, ∀ g, chi (a.val g) = chi g) ∧
        ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
          Irr.galoisConjugate hAmbient sigma Xhat = Xhat := by
  obtain ⟨thetaHat, hextQ, hgenQ⟩ :=
    exists_rational_source_extension F.phi (C.levi J) (F.levi_map J) theta hinv
  let rho := linearCharacterRepresentation (complexLine theta)
  have hirr : IsIrreducible rho := linearCharacterRepresentation_irreducible _
  let Xi := linearCharacterRepresentation (complexLine thetaHat)
  have hext : ∀ l, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l := by
    intro l
    change (Algebra.lsmul ℂ ℂ (Fin 1 → ℂ)) (((thetaHat (lowerHom F.phi (C.levi J) 1 l) : ℚ) : ℂ)) =
      (Algebra.lsmul ℂ ℂ (Fin 1 → ℂ)) (((theta l : ℚ) : ℂ))
    rw [hextQ]
  let Lambda := sourceCharacter C J rho hirr
  let Lhat := Irr.ofOrdinary
    (CyclicLiftFiniteCyclotomicModelR16.ordinary F.phi (C.levi J) 1 rho Xi hext hirr)
  have hLambdaValue (l : C.levi J) : Lambda l = ((theta l : ℚ) : ℂ) := by
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter (complexLine theta)).character l = _
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _
  have hLhatValue (h : carrier F.phi (C.levi J) 1) : Lhat h = ((thetaHat h : ℚ) : ℂ) := by
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter (complexLine thetaHat)).character h = _
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _
  have hLhatClosure (h : carrier F.phi (C.levi J) 1) :
      Lhat.closureValue h = algebraMap ℚ cyclotomicClosure (thetaHat h : ℚ) := by
    apply Subtype.ext
    simpa using (Irr.closureValue_coe Lhat h).trans (hLhatValue h)
  have hLambda : Lambda.field = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro l
    rw [hLambdaValue]
    exact IntermediateField.mem_bot.mpr ⟨(theta l : ℚ), rfl⟩
  have hfixBot (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
      FixesFieldInCyclotomicClosure ⊥ sigma := by
    intro x hx
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
    have he : x = algebraMap ℚ cyclotomicClosure q := by
      apply Subtype.ext
      simpa using hq.symm
    rw [he, sigma.commutes]
  obtain ⟨Xhat, W, hX, hInv, hW, hmultiple, hReturn, hUnused⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext
      hAmbient hHP chi hocc
  refine ⟨thetaHat, hextQ, hgenQ, Xhat, hX, hInv, ?_⟩
  intro sigma
  have hfixLambda : FixesFieldInCyclotomicClosure Lambda.field sigma := by
    rw [hLambda]
    exact hfixBot sigma
  have hfixChi : FixesFieldInCyclotomicClosure chi.field sigma := by
    rw [hchi]
    exact hfixBot sigma
  obtain ⟨aE, hLevi, hLower, hUpper, hUnique⟩ := hReturn sigma hfixLambda hfixChi
  have ha : (1 : Subgroup.zpowers F.phi →* ℂˣ) = aE := by
    apply hUnique 1
    intro h
    change (sigma (Lhat.closureValue h) : ℂ) =
      ((1 : Subgroup.zpowers F.phi →* ℂˣ) (h : Ambient F.phi).right : ℂ) * Lhat h
    rw [hLhatClosure, sigma.commutes, hLhatValue]
    simp
  rw [← ha] at hUpper
  simpa only [MonoidHom.one_comp, Irr.twist_one] using hUpper

end Feit.E7A1D6PrincipalFixedUpperR54
