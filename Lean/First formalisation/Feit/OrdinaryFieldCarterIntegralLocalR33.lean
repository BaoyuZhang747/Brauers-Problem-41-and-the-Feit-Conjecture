import Feit.CarterCuspidalLocalCorollaryR29
import Feit.CuspidalIntegralRecenteringR32

/-! Same original Carter data and signed family; normalize only by integral q shifts. -/
noncomputable section
namespace Feit.OrdinaryFieldCarterIntegralLocalR33
set_option Elab.async false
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
local notation "lambda" => sourceCharacter C J rho hirr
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
  (a : ℤ)
  (xi alpha : ℂ) (m : ℕ) (hm : 0 < m) (hxi : xi ^ m = 1)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) = xi * ((q0 : K) : ℂ) ^ a)
  (halpha : alpha ^ f = xi)
  (UG : Set (Irr G)) (omegaG : UG → ℂ)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda

section Local
variable {Kv Ω : Type*} [Field Kv] [Field Ω] [CharZero Ω] [Algebra ℚ Kv]
  [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
  (iK : K →ₐ[ℚ] Kv) (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
    j z = algebraMap Kv Ω (iK ⟨z, hz⟩))

local notation "thetaKv" => OriginalAdjointLocalValuesR29.localValues
  F.phi (C.levi J) (F.levi_map J) pi psi (lambda) thetaH hquot K hlambdaK iK

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hNL hQL
  hocc hchiK hf horder hq hm hxi hfull halpha hFrob hcompat in
/-- Recenter the original full scalar family by its integral q exponent.
The existing Carter corollary is then used with k=0 and r=1. -/
theorem exists_local
    (D : CuspidalSignedFrobeniusFamilyR29.Data Kv H psi f
      (Units.map iK.toMonoidHom (bK)) (Units.map iK.toMonoidHom q0) (thetaKv))
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input (HL) Ω j) :
    (∃ t : cyclotomicClosureˣ, ((t : cyclotomicClosure) : ℂ) = alpha ∧
      ∃ Xhat : Irr (Ambient F.phi),
        (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
        ∀ sigma : Ω ≃ₐ[Kv] Ω, ∃ ell : Subgroup.zpowers F.phi →* ℂˣ,
          Irr.galoisConjugate hAmbient (localRestriction j sigma) Xhat =
            Xhat.twist (ell.comp (proj)) ∧
          j (LinearCharacterGalois.closure ell (generatorAut F.phi) : cyclotomicClosure) =
            sigma (j (t : cyclotomicClosure)) / j (t : cyclotomicClosure)) ∧
    (∀ eta : Irr G, Feit.characterInnerProduct (NormalInd).character (eta : G → ℂ) ≠ 0 →
      ∃ hU : eta ∈ UG, omegaG ⟨eta, hU⟩ = xi) := by
  classical
  have hp : p ≠ 0 := hstruct.2.2.2.2.1.prime.ne_zero
  let qL : (lambda).fieldˣ := Units.mk0 ((p : (lambda).field) ^ f)
    (pow_ne_zero f (Nat.cast_ne_zero.mpr hp))
  let xiL : (lambda).fieldˣ := bLambda / qL ^ a
  let inc := IntermediateField.inclusion hlambdaK
  let xiK : Kˣ := Units.map inc.toMonoidHom xiL
  have hqL : Units.map inc.toMonoidHom qL = q0 := by
    apply Units.ext
    change inc ((p : (lambda).field) ^ f) = (q0 : K)
    rw [map_pow, map_natCast, hq]
  have hb : (bK) = xiK * q0 ^ a := by
    dsimp [xiK, xiL]
    rw [map_div, map_zpow]
    change Units.map inc.toMonoidHom bLambda =
      Units.map inc.toMonoidHom bLambda / (Units.map inc.toMonoidHom qL) ^ a * q0 ^ a
    rw [hqL]
    exact (div_mul_cancel _ _).symm
  have hqLC : (((qL : (lambda).field) : ℂ)) = ((q0 : K) : ℂ) := by
    have h := congrArg (fun u : Kˣ => ((u : K) : ℂ)) hqL
    exact h
  have hxiLC : (((xiL : (lambda).field) : ℂ)) = xi := by
    have hq0C : ((q0 : K) : ℂ) ≠ 0 := by exact_mod_cast q0.ne_zero
    change (lambda).field.toSubfield.subtype ((bLambda / qL ^ a : (lambda).fieldˣ) : (lambda).field) = xi
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, map_div₀ (lambda).field.toSubfield.subtype, map_zpow₀ (lambda).field.toSubfield.subtype]
    change (((bLambda : (lambda).field) : ℂ) / (((qL : (lambda).field) : ℂ) ^ a)) = xi
    rw [hqLC, hfull]
    exact mul_div_cancel_right₀ xi (zpow_ne_zero a hq0C)
  have hlocal : Units.map iK.toMonoidHom (bK) =
      Units.map iK.toMonoidHom xiK * (Units.map iK.toMonoidHom q0) ^ a := by
    rw [hb, map_mul, map_zpow]
  let D0 := CuspidalIntegralRecenteringR32.recentered psi f
    (Units.map iK.toMonoidHom (bK)) (Units.map iK.toMonoidHom xiK)
    (Units.map iK.toMonoidHom q0) (thetaKv) a hlocal D
  have hfull0 : (((xiL : (lambda).field) : ℂ)) = xi * ((1 : K) : ℂ) ^ f := by
    simpa only [IntermediateField.coe_one, one_pow, mul_one] using hxiLC
  have hr0 : (((1 : K) : ℂ)) = ((p : ℝ) ^ (((0 : ℤ) : ℝ) / 2) : ℝ) := by
    simp
  exact CarterCuspidalLocalCorollaryR29.exists_local
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (f := f) (hf := hf) (horder := horder) (bLambda := xiL) (q0 := q0) (hq := hq)
    (r := 1) (hr := one_ne_zero) (a := 0) (hrOriginal := hr0)
    (xi := xi) (alpha := alpha) (m := m) (hm := hm) (hxi := hxi)
    (hfull := hfull0) (halpha := halpha) (UG := UG) (omegaG := omegaG) (hFrob := hFrob)
    (iK := iK) (j := j) (hcompat := hcompat) (D := D0) (hcompare := hcompare)
end Local
end Feit.OrdinaryFieldCarterIntegralLocalR33
