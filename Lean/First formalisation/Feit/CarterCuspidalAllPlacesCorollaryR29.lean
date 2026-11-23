import Feit.CarterCuspidalLocalCorollaryR29

/-! The actual indexed local systems expose forall v, exists X_v, forall sigma.
The external source interpretation identifies V with all finite places of K
of residue characteristic different from p, and Kv/Omega/iK with the actual
completion, its algebraic closure and original embedding. No realization of
one extension simultaneously at every place is asserted or needed. -/
noncomputable section
namespace Feit.CarterCuspidalAllPlacesCorollaryR29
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
  {b : P.Base} {B : BNSubgroups G} (C : RootCoordinates P b B)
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
  (hNL : BrauerRealisationInput
    (Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
  (hQL : letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier F.phi (C.levi J) 1 ⧸
      Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "NormalInd" => Representation.ind (Subgroup.subtype (C.parabolic b J))
  (standardInflated C (geo) J hJ rho)
local notation "HL" => carrier F.phi (C.levi J) 1
local notation "NL" => Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)
local notation "lambda" => sourceCharacter C J rho hirr
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk d rho hirr)
    (MulEquiv.symm (lowerEquiv F.phi (C.levi J) 1)))
local notation "proj" => (SemidirectProduct.rightHom : Ambient F.phi →* Subgroup.zpowers F.phi)

variable (chi : Irr G)
  (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
      J hJ rho)).character (chi : G → ℂ) ≠ 0)
  (K : IntermediateField ℚ ℂ) (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
  {H : Type*} [Group H] [Finite H] (pi : C.levi J →* H) (psi : MulAut H)
  (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input F.phi (C.levi J) (F.levi_map J)
    pi psi (sourceCharacter C J rho hirr) thetaH)
  (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
  (bLambda : (sourceCharacter C J rho hirr).fieldˣ)
  (q0 : Kˣ) (hq : (q0 : K) = (p : K) ^ f)
  (r : K) (hr : r ≠ 0) (a : ℤ)
  (hrOriginal : (r : ℂ) = ((p : ℝ) ^ ((a : ℝ) / 2) : ℝ))
  (xi alpha : ℂ) (m : ℕ) (hm : 0 < m) (hxi : xi ^ m = 1)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) = xi * (r : ℂ) ^ f)
  (halpha : alpha ^ f = xi)
  (UG : Set (Irr G)) (omegaG : UG → ℂ)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda

set_option Elab.async false

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hNL hQL
  hocc hchiK hf horder hq hr hrOriginal hm hxi hfull halpha hFrob in
theorem exists_at_each_place
    {V : Type*} (Kv Ω : V → Type*) [∀ v, Field (Kv v)] [∀ v, Field (Ω v)]
    [∀ v, CharZero (Ω v)] [∀ v, Algebra ℚ (Kv v)]
    [∀ v, Algebra (Kv v) (Ω v)] [∀ v, IsScalarTower ℚ (Kv v) (Ω v)]
    (iK : ∀ v, K →ₐ[ℚ] Kv v) (j : ∀ v, cyclotomicClosure →ₐ[ℚ] Ω v)
    (hcompat : ∀ v (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j v z = algebraMap (Kv v) (Ω v) (iK v ⟨z, hz⟩))
    (D : ∀ v, CuspidalSignedFrobeniusFamilyR29.Data (Kv v) H psi f
      (Units.map (iK v).toMonoidHom (bK)) (Units.map (iK v).toMonoidHom q0)
      (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
        pi psi (lambda) thetaH hquot K hlambdaK (iK v)))
    (hcompare : ∀ v, CyclotomicVirtualTraceComparisonInputR29.Input (HL) (Ω v) (j v)) :
    (∀ v : V, ∃ t : cyclotomicClosureˣ, ((t : cyclotomicClosure) : ℂ) = alpha ∧
      ∃ Xhat : Irr (Ambient F.phi),
        (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
        ∀ sigma : Ω v ≃ₐ[Kv v] Ω v, ∃ ell : Subgroup.zpowers F.phi →* ℂˣ,
          Irr.galoisConjugate hAmbient (localRestriction (j v) sigma) Xhat =
            Xhat.twist (ell.comp (proj)) ∧
          j v (LinearCharacterGalois.closure ell (generatorAut F.phi) : cyclotomicClosure) =
            sigma (j v (t : cyclotomicClosure)) / j v (t : cyclotomicClosure)) ∧
    (∀ eta : Irr G, Feit.characterInnerProduct (NormalInd).character (eta : G → ℂ) ≠ 0 →
      ∃ hU : eta ∈ UG, omegaG ⟨eta, hU⟩ = xi) := by
  refine ⟨?_, hFrob⟩
  intro v
  exact (CarterCuspidalLocalCorollaryR29.exists_local
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (f := f) (hf := hf) (horder := horder) (bLambda := bLambda) (q0 := q0) (hq := hq)
    (r := r) (hr := hr) (a := a) (hrOriginal := hrOriginal) (xi := xi) (alpha := alpha)
    (m := m) (hm := hm) (hxi := hxi) (hfull := hfull) (halpha := halpha)
    (UG := UG) (omegaG := omegaG) (hFrob := hFrob) (iK := iK v) (j := j v)
    (hcompat := hcompat v) (D := D v) (hcompare := hcompare v)).1

#check exists_at_each_place

end Feit.CarterCuspidalAllPlacesCorollaryR29
