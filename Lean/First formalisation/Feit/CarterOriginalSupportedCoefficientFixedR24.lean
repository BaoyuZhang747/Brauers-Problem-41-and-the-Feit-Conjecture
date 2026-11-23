import Feit.CarterOriginalSupportUnitR17
import Feit.CarterCoefficientSupportSpaceR16
import Feit.CarterNormalizedCoefficientFixedR17
import Feit.CarterExtremePositiveNormalizationOverR17

/-! A retained supported positive-quadratic operator on the original complex
induced carrier is fixed by the SAME pointwise source coefficient return.
Its coefficient unit is recovered from that operator; no family, model or
normalization is chosen again. The actual relative ray supplies the required
nonidentity double coset. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalSupportedCoefficientFixedR24
open Representation CoinducedSupportEvaluationR16 CoinducedDoubleCosetDecompositionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CarterCoefficientIntertwinerR15 CarterCoefficientSupportSpaceR16
open CarterPairCoefficientR15 ParabolicLeviProjectionR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]

local notation "split" => hgeo.full b J hJ
local notation "Z" => rho.comp (LeviSplit.projection (split))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) Z
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J)) Z

private theorem scalarExtension_self :
    coordinateScalarExtension (algebraMap ℂ ℂ) rho = rho := by
  apply MonoidHom.ext
  intro l
  change Matrix.toLin' (LinearMap.toMatrix' (rho l)) = rho l
  exact Matrix.toLin'_toMatrix' (rho l)

include hBN hproduct hroot pin in
theorem normalized_supported_fixed (w : D.W) (hw : pairStabilizes C J rho w)
    (hout : C.representative w ∉ C.parabolic b J)
    (A : IntertwiningMap R R)
    (hA : A ∈ supportSpace (C.parabolic b J) Z (C.representative w))
    (hne : A ≠ 0) (parameter : ℚ) (hparameter : 1 < parameter)
    (hquad : A.toLinearMap * A.toLinearMap =
      ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1)
    (gamma : ℂ ≃+* ℂ)
    (S : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ))
    (hS : ∀ l x, S (rho l x) = rho l (S x))
    (AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP)
    (hAC : ∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise gamma S f.val)
    (f : CP) : AC (A f) = A (AC f) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  letI : IsIrreducible (coordinateScalarExtension (algebraMap ℂ ℂ) rho) := by
    rw [scalarExtension_self C J rho]
    infer_instance
  letI : Nontrivial rho.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) rho.asModule
  letI : Nontrivial (Fin d → ℂ) := rho.asModuleEquiv.symm.toEquiv.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using
      (Module.finrank_pos : 0 < Module.finrank ℂ (Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨T, hT, heq⟩ := CarterOriginalSupportUnitR17.exists_coefficient_unit
    C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ rho w hw A hne (by
      intro x v hx
      exact hA v x (fun he => hx ((cell_eq_iff (C.parabolic b J) x
        (C.representative w)).mpr he)))
  have heqL := congrArg IntertwiningMap.toLinearMap heq
  let M : Module.End ℂ CP := (coefficientThetaMap
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (split).disjoint (split).product rho
    (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hw)
    T.val hT).toLinearMap
  have hM : (1 : ℂ) • M = A.toLinearMap :=
    (one_smul ℂ M).trans heqL.symm
  have hquadT : ((1 : ℂ) • M) ^ 2 =
      ((parameter : ℂ) - 1) • ((1 : ℂ) • M) + (parameter : ℂ) • 1 := by
    calc
      ((1 : ℂ) • M) ^ 2 = A.toLinearMap ^ 2 :=
        congrArg (fun F : Module.End ℂ CP => F ^ 2) hM
      _ = ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1 :=
        (pow_two A.toLinearMap).trans hquad
      _ = ((parameter : ℂ) - 1) • ((1 : ℂ) • M) + (parameter : ℂ) • 1 :=
        congrArg (fun F : Module.End ℂ CP =>
          ((parameter : ℂ) - 1) • F + (parameter : ℂ) • 1) hM.symm
  have hf := CarterNormalizedCoefficientFixedR17.normalized_fixed_of_value
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (split).disjoint (split).product rho
    (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hw)
    T hT gamma S hS hout 1 one_ne_zero parameter hparameter hquadT AC hAC f
  calc
    AC (A f) = AC (((1 : ℂ) • M) f) :=
      congrArg AC (LinearMap.congr_fun hM.symm f)
    _ = ((1 : ℂ) • M) (AC f) := hf
    _ = A (AC f) := LinearMap.congr_fun hM (AC f)

include hBN hproduct hroot pin in
theorem ray_supported_fixed (longest : SubsystemLongestChoices C)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (A : IntertwiningMap R R)
    (hA : A ∈ supportSpace (C.parabolic b J) Z
      (C.representative (chosenWeyl C hBN hroot hgeo longest J rho q hq)))
    (hne : A ≠ 0) (parameter : ℚ) (hparameter : 1 < parameter)
    (hquad : A.toLinearMap * A.toLinearMap =
      ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1)
    (gamma : ℂ ≃+* ℂ)
    (S : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ))
    (hS : ∀ l x, S (rho l x) = rho l (S x))
    (AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP)
    (hAC : ∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise gamma S f.val)
    (f : CP) : AC (A f) = A (AC f) := by
  have hid := scalarExtension_self C J rho
  letI : IsIrreducible (coordinateScalarExtension (algebraMap ℂ ℂ) rho) := by
    rw [hid]
    infer_instance
  have hqC : q ∈ relativeGamma C hgeo longest J
      (coordinateScalarExtension (algebraMap ℂ ℂ) rho) := by
    rw [hid]
    exact hq
  have hout := CarterExtremePositiveNormalizationOverR17.representative_not_mem
    C hBN hroot hgeo longest J hJ rho q hqC hproduct pin
  have hout' : C.representative (chosenWeyl C hBN hroot hgeo longest J rho q hq) ∉
      C.parabolic b J := by
    simpa only [hid] using hout
  exact normalized_supported_fixed C hBN hproduct hroot hgeo pin J hJ rho
    (chosenWeyl C hBN hroot hgeo longest J rho q hq)
    (chosen_pair C hBN hroot hgeo longest J rho q hq)
    hout' A hA hne parameter hparameter hquad gamma S hS AC hAC f

end Feit.CarterOriginalSupportedCoefficientFixedR24
