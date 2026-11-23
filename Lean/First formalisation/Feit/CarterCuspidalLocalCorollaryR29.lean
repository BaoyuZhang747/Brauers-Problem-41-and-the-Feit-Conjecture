import Feit.CarterLocalPhaseTransferR29
import Feit.CuspidalSameRootLocalExtensionR29
import Feit.OriginalAdjointLocalValuesR29
import Feit.SameRootLocalFieldAttachmentR29
import Feit.OriginalHarishChandraFrobeniusRootInputR29
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Original non-toral Corollary 4.13. The full Frobenius scalar is given in
the source character field by its separately cited field theorem; its image
in K is constructed. The raw signed family uses the actual quotient character
and local values before either the normalization root or embedding j is chosen.
The local theorem chooses one extension before every coefficient automorphism.
The indexed theorem exposes the manuscript's forall-place quantifier; its
source interpretation identifies the index with all finite places ell != p.
The algebraic-group, cohomological and place interpretations remain explicit
external applicability data, not consequences of abstract root coordinates. -/
noncomputable section
namespace Feit.CarterCuspidalLocalCorollaryR29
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

section Local
variable {Kv Ω : Type*} [Field Kv] [Field Ω] [CharZero Ω] [Algebra ℚ Kv]
  [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
  (iK : K →ₐ[ℚ] Kv) (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
    j z = algebraMap Kv Ω (iK ⟨z, hz⟩))

local notation "thetaKv" => OriginalAdjointLocalValuesR29.localValues
  F.phi (C.levi J) (F.levi_map J) pi psi (lambda) thetaH hquot K hlambdaK iK

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hNL hQL
  hocc hchiK hf horder hq hr hrOriginal hm hxi hfull halpha hFrob hcompat in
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
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hxieq : xi = (((bK : Kˣ) : K) : ℂ) / (r : ℂ) ^ f := by
    apply (eq_div_iff (pow_ne_zero f hrC)).2
    exact hfull.symm
  have hximem : xi ∈ K := by
    rw [hxieq]
    exact K.div_mem ((bK : Kˣ) : K).property (K.pow_mem r.property f)
  let xiK : K := ⟨xi, hximem⟩
  have hbK : ((bK : Kˣ) : K) = xiK * r ^ f := by
    apply Subtype.ext
    exact hfull
  obtain ⟨t, ht, hpowerK, hlocalpower⟩ :=
    SameRootLocalFieldAttachmentR29.exists_same_root K iK j hcompat xiK alpha f m
      hf hm halpha hxi
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hstruct.2.2.2.2.1.prime.ne_zero
  have hpKv : (p : Kv) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero iK).2 hpK
  have hrKv : iK r ≠ 0 := (map_ne_zero iK).2 hr
  have hbKv : (Units.map iK.toMonoidHom (bK) : Kv) = iK xiK * (iK r) ^ f := by
    change iK ((bK : Kˣ) : K) = _
    rw [hbK, map_mul, map_pow]
  have hqKv : (Units.map iK.toMonoidHom q0 : Kv) = (p : Kv) ^ f := by
    change iK (q0 : K) = _
    rw [hq, map_pow, map_natCast]
  have htheta (l : C.levi J) : (theta) (lowerEquiv F.phi (C.levi J) 1 l) = (lambda) l := by
    change rho.character ((lowerEquiv F.phi (C.levi J) 1).symm
      ((lowerEquiv F.phi (C.levi J) 1) l)) = rho.character l
    rw [MulEquiv.symm_apply_apply]
  have hthetaK : (theta).field ≤ K :=
    OriginalAdjointLocalValuesR29.lower_field_le F.phi (C.levi J) (lambda) K hlambdaK
      (theta) htheta
  have hvalues (l : C.levi J) : algebraMap Kv Ω ((thetaKv) (pi l)) =
      j ((theta).closureValue (lowerEquiv F.phi (C.levi J) 1 l)) :=
    OriginalAdjointLocalValuesR29.lower_value_dictionary F.phi (C.levi J) (F.levi_map J)
      pi psi (lambda) thetaH hquot K hlambdaK iK j hcompat (theta) htheta l
  obtain ⟨X0, hX0⟩ := CuspidalSameRootLocalExtensionR29.exists_extension K iK j hcompat
    F.phi (C.levi J) (F.levi_map J) pi psi hquot.2.1 f horder
    (Units.map iK.toMonoidHom (bK)) (Units.map iK.toMonoidHom q0) (thetaKv) D
    (p : Kv) (iK r) (iK xiK) t hpKv hrKv hlocalpower hbKv hqKv hpowerK
    (theta) hthetaK hHL hNL hQL hvalues hcompare
  obtain ⟨Xhat, hres, hreturn⟩ := CarterLocalPhaseTransferR29.exists_upper
    C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
    F J hJ rho hirr hcusp hAmbient hHP hHL K iK j hcompat t
    chi hocc hlambdaK hchiK X0 hX0
  exact ⟨⟨t, ht, Xhat, hres, hreturn⟩, hFrob⟩


#check exists_local

end Local
end Feit.CarterCuspidalLocalCorollaryR29
