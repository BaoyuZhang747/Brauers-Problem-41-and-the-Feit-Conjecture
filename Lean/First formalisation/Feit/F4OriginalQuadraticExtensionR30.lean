import Feit.F4FieldFlagOperatorsR30
import Feit.F4QuadraticPrimitiveR30
import Feit.F4OriginalStableBlockR29
import Feit.F4OriginalConstituentBlockR30
import Feit.SourceHeckeSelectedCopiesR15

/-! The manuscript's corrected operator on the same primitive flag range
over k=Q(sqrt2). Its complexified normal restriction is the prescribed chi;
this is an actual k-model, not an inference from character fixedness. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalQuadraticExtensionR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4RationalFullActionR30 F4FieldFlagOperatorsR30 F4QuadraticPrimitiveR30
open RationalHeckeCornerR2 RationalMatrixBaseChangeR2 StandardMatrixProductCornerR2
open MatrixComponentRangeR14 CyclicAutomorphismAmbient

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

include hQFull in
theorem quadratic_inner (i : ι) (J : (Matrix (n i) (n i) quadraticField)ˣ)
    (hJ : ∀ M : Matrix (n i) (n i) quadraticField,
      StableHeckeInvolutionInputR29.scalarDiagram quadraticField n H.decomposition H.diagram
        (Pi.single i M) = Pi.single i (J.val * M * J.inv))
    (M : Matrix (n i) (n i) quadraticField) :
    (fieldGamma sigma f hr D quadraticField).val *
      (component n (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
        (matrixDecomposition n H.decomposition
          (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
          (full sigma f hr D QFull quadraticField)) i M).toLinearMap *
      (fieldGamma sigma f hr D quadraticField).inv =
    (component n (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
      (matrixDecomposition n H.decomposition
        (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
        (full sigma f hr D QFull quadraticField)) i (J.val * M * J.inv)).toLinearMap := by
  have ht : fieldDiagram sigma f hr D quadraticField n H
      ((splitBaseChange quadraticField n H.decomposition).symm (Pi.single i M)) =
      (splitBaseChange quadraticField n H.decomposition).symm
        (Pi.single i (J.val * M * J.inv)) := by
    apply (splitBaseChange quadraticField n H.decomposition).injective
    rw [AlgEquiv.apply_symm_apply]
    exact hJ M
  have he := field_full_intertwining sigma f hr D quadraticField n H QFull hQFull
    ((splitBaseChange quadraticField n H.decomposition).symm (Pi.single i M))
  rw [ht] at he
  have hm := congrArg
    (fun T : Module.End quadraticField (quadraticField ⊗[ℚ] (Flag sigma f hr D → ℚ)) =>
      T * (fieldGamma sigma f hr D quadraticField).inv) he
  simpa only [component, matrixDecomposition, AlgEquiv.trans_apply,
    mul_assoc, Units.val_inv, mul_one] using hm

include hQFull in
theorem exists_original_quadratic_extension
    (hStable : StableInvolutionInput sigma f hr D n H)
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (chi : Irr (fixed sigma (2 * f))) (hchi : Principal sigma f hr D chi)
    (hinv : ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    ∃ i, ∃ R : Representation quadraticField (Ambient (automorphism sigma (2 * f) hr))
        (LinearMap.range (quadraticPrimitive sigma f hr D n H QFull i).toLinearMap),
      (∀ g, R (SemidirectProduct.inl g) =
        (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation g) ∧
      Nonempty (Representation.Equiv chi.realization.representation
        (IntegralReduction.baseChange (O := quadraticField) (k := ℂ)
          (M := LinearMap.range (quadraticPrimitive sigma f hr D n H QFull i).toLinearMap)
          (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation)) := by
  obtain ⟨i, ⟨hi, hcrit⟩, _⟩ :=
    F4OriginalConstituentBlockR30.exists_unique_block sigma f hr D n H chi hchi
  have hcomm := (hcrit (automorphism sigma (2 * f) hr)
    (F4OriginalFlagOperatorsR29.gamma sigma f hr D)
    (F4OriginalFlagOperatorsR29.gamma_covariance sigma f hr D)).mpr hinv
  obtain ⟨J, hJ, hinner⟩ := hStable i
    (F4OriginalStableBlockR29.stable_factor_of_commutes sigma f hr D n H i hcomm)
  have hDp : fieldGamma sigma f hr D quadraticField ^
      orderOf (automorphism sigma (2 * f) hr) = 1 := by
    rw [horder]; exact fieldGamma_period sigma f hr D quadraticField
  have hJp : J ^ orderOf (automorphism sigma (2 * f) hr) = 1 := by
    rw [horder, pow_mul, hJ, one_pow]
  let p := rationalIdempotent n H.decomposition i (H.coordinate i)
  have hp := RationalStandardPrimitiveR18.rational_primitive n H.decomposition i (H.coordinate i)
  have hpi := RationalStandardPrimitiveR18.rational_factor_ne_zero n H.decomposition i (H.coordinate i)
  let R := SourceHeckeSelectedCopiesR15.extension n H.decomposition
    (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
    (full sigma f hr D QFull quadraticField) i (fieldGamma sigma f hr D quadraticField)
    J (quadratic_inner sigma f hr D n H QFull hQFull i J hinner)
    (automorphism sigma (2 * f) hr) (fieldGamma_covariance sigma f hr D quadraticField)
    hDp hJp p hp hpi
  refine ⟨i, R, ?_, ?_⟩
  · exact SourceHeckeSelectedCopiesR15.extension_inl n H.decomposition
      (IntegralReduction.baseChange (k := quadraticField) (normal sigma f hr D))
      (full sigma f hr D QFull quadraticField) i (fieldGamma sigma f hr D quadraticField)
      J (quadratic_inner sigma f hr D n H QFull hQFull i J hinner)
      (automorphism sigma (2 * f) hr) (fieldGamma_covariance sigma f hr D quadraticField)
      hDp hJp p hp hpi
  · have hi' : Nonempty (Representation.Equiv chi.realization.representation
        (rationalRangeRepresentation n H.decomposition (complexFlag sigma f hr D)
          H.full i (H.coordinate i))) := by
      change Nonempty (Representation.Equiv chi.realization.representation
        (RepresentationIdempotentCornerR2.rangeRepresentation (complexFlag sigma f hr D)
          (rationalImage n H.decomposition (complexFlag sigma f hr D) H.full i (H.coordinate i))))
      rw [← matrixIdempotent_eq_rationalImage n H.decomposition
        (complexFlag sigma f hr D) H.full i (H.coordinate i)]
      exact hi
    exact ⟨(hi'.some.trans (RepresentationRangeCarrierR14.rangeRepresentationEquiv
      (complexFlag sigma f hr D)
      (rationalImage n H.decomposition (complexFlag sigma f hr D) H.full i (H.coordinate i)))).trans
        (toComplex sigma f hr D n H QFull hQFull i).symm⟩

end Feit.F4OriginalQuadraticExtensionR30
