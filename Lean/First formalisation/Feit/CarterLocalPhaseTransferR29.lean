import Feit.CarterConnectedCentreFixedPairR28
import Feit.CyclicLeviPrescribedCharacterR29
import Feit.CyclicLeviPhaseLineTransportR29
import Feit.LocalCyclotomicRestrictionR29

/-! Transfer an already proved local lower response through the actual original
fixed-pair theorem. The selected lower character is put on the prescribed rho
space, then one upper extension is selected before every local automorphism.
The quotient response is evaluated through the actual compatible embedding. -/
noncomputable section
namespace Feit.CarterLocalPhaseTransferR29
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "NormalInd" => Representation.ind (Subgroup.subtype (C.parabolic b J))
  (standardInflated C (geo) J hJ rho)
local notation "HL" => carrier F.phi (C.levi J) 1
local notation "NL" => Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk d rho hirr)
      (MulEquiv.symm (lowerEquiv F.phi (C.levi J) 1)))
local notation "proj" => (SemidirectProduct.rightHom : Ambient F.phi →* Subgroup.zpowers F.phi)

variable {Kv Ω : Type*} [Field Kv] [Field Ω] [Algebra ℚ Kv] [Algebra ℚ Ω]
  [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
  (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Kv)
  (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
    j z = algebraMap Kv Ω (iK ⟨z, hz⟩))
  (t : cyclotomicClosureˣ)

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hcompat in
theorem exists_upper
    (chi : Irr G)
    (hocc : Feit.characterInnerProduct (NormalInd).character (chi : G → ℂ) ≠ 0)
    (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
    (X0 : CharacterExtensions NL (theta))
    (hX0 : letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
      ∀ sigma : Ω ≃ₐ[Kv] Ω, ∃ ell : HL ⧸ NL →* cyclotomicClosureˣ,
        (ell (QuotientGroup.mk' NL (CyclicLiftQuotientR14.generator F.phi (C.levi J) 1)) :
          cyclotomicClosure) = localRestriction j sigma (t : cyclotomicClosure) /
            (t : cyclotomicClosure) ∧
        Irr.galoisConjugate hHL (localRestriction j sigma) X0.val =
          X0.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine ell).comp
            (QuotientGroup.mk' NL))) :
    ∃ Xhat : Irr (Ambient F.phi),
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      ∀ sigma : Ω ≃ₐ[Kv] Ω, ∃ a : Subgroup.zpowers F.phi →* ℂˣ,
        Irr.galoisConjugate hAmbient (localRestriction j sigma) Xhat =
          Xhat.twist (a.comp (proj)) ∧
        j (LinearCharacterGalois.closure a (generatorAut F.phi) : cyclotomicClosure) =
          sigma (j (t : cyclotomicClosure)) / j (t : cyclotomicClosure) := by
  classical
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  obtain ⟨Xi, hext, hXi⟩ :=
    CyclicLeviPrescribedCharacterR29.exists_representation F.phi (C.levi J) rho hirr X0
  let Lhat : Irr HL := Irr.ofOrdinary
    (CyclicLiftFiniteCyclotomicModelR16.ordinary F.phi (C.levi J) 1 rho Xi hext hirr)
  have hLhat : Lhat = X0.val := by
    ext h
    exact congrFun hXi h
  obtain ⟨Xhat, W, hres, hinvariant, hcomponent, hmultiple, hreturn, hmatched⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext
      hAmbient hHP chi hocc
  refine ⟨Xhat, hres, ?_⟩
  intro sigma
  have hfixLambda : FixesFieldInCyclotomicClosure (sourceCharacter C J rho hirr).field
      (localRestriction j sigma) := fun z hz =>
    LocalCyclotomicRestrictionR29.localRestriction_fixes K iK j hcompat sigma z (hlambdaK hz)
  have hfixChi : FixesFieldInCyclotomicClosure chi.field (localRestriction j sigma) :=
    fun z hz => LocalCyclotomicRestrictionR29.localRestriction_fixes K iK j hcompat sigma z
      (hchiK hz)
  obtain ⟨ell, hell, hXell⟩ := hX0 sigma
  let a0 := CyclicLeviPhaseLineTransportR29.line F.phi (C.levi J) (F.levi_map J) ell
  have hLline (h : HL) : (localRestriction j sigma (Lhat.closureValue h) : ℂ) =
      (a0 (h : Ambient F.phi).right : ℂ) * Lhat h := by
    rw [hLhat]
    exact CyclicLeviPhaseLineTransportR29.coefficient_return F.phi (C.levi J)
      (F.levi_map J) X0.val hHL (localRestriction j sigma) ell hXell h
  obtain ⟨a, haL, haP, haX, huniq⟩ := hreturn (localRestriction j sigma) hfixLambda hfixChi
  have ha : a0 = a := huniq a0 hLline
  refine ⟨a0, ?_, ?_⟩
  · rw [ha]
    exact haX
  · have hgen : (a0 (generatorAut F.phi) : ℂ) =
        ((localRestriction j sigma (t : cyclotomicClosure) / (t : cyclotomicClosure) :
          cyclotomicClosure) : ℂ) := by
      change (CyclicLeviPhaseLineTransportR29.line F.phi (C.levi J) (F.levi_map J) ell
        (generatorAut F.phi) : ℂ) = _
      rw [CyclicLeviPhaseLineTransportR29.line_generator]
      exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) hell
    have hz : (LinearCharacterGalois.closure a0 (generatorAut F.phi) : cyclotomicClosure) =
        localRestriction j sigma (t : cyclotomicClosure) / (t : cyclotomicClosure) := by
      apply Subtype.ext
      rw [LinearCharacterGalois.closure_coe]
      exact hgen
    rw [hz]
    exact LocalCyclotomicRestrictionR29.localRestriction_ratio j sigma (t : cyclotomicClosure)

end Feit.CarterLocalPhaseTransferR29
