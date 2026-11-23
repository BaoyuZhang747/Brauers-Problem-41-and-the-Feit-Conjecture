import Feit.F4OriginalQuadraticExtensionR30
import Feit.CyclicComplexCharacterReturnR20

/-! One actual quadratic-field model gives the prescribed stable upper
extension before every coefficient automorphism fixing the common eighth
cyclotomic field. The k-model and its exact scalar-extension comparison
remain visible, rather than inferred from character fixedness. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4StableQuadraticUpperStageProbeR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4QuadraticPrimitiveR30 CyclicAutomorphismAmbient

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

include hQFull in
theorem exists_stable_upper
    (hStable : StableInvolutionInput sigma f hr D n H)
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (chi : Irr (fixed sigma (2 * f))) (hchi : Principal sigma f hr D chi)
    (hinv : ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    ∃ i, ∃ Rk : Representation quadraticField (Ambient (automorphism sigma (2 * f) hr))
        (LinearMap.range (quadraticPrimitive sigma f hr D n H QFull i).toLinearMap),
      ∃ t : Representation.Equiv chi.realization.representation
        (IntegralReduction.baseChange (O := quadraticField) (k := ℂ)
          (M := LinearMap.range (quadraticPrimitive sigma f hr D n H QFull i).toLinearMap)
          (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation),
      (∀ g, Rk (SemidirectProduct.inl g) =
        (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation g) ∧
      ∃ R : Representation ℂ (Ambient (automorphism sigma (2 * f) hr))
          (Fin chi.realization.degree → ℂ),
        R = CyclicComplexConstituentExtensionR20.extension
          (automorphism sigma (2 * f) hr) Rk
          (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation
          chi.realization.representation t ∧
        IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = chi.realization.representation g) ∧
        ∀ (s : ℂ ≃+* ℂ), (∀ z : ℂ, z ∈ cyclotomicField 8 → s z = z) →
          ∀ a, s (R.character a) = R.character a := by
  trace "F4_UPPER_STAGE_00_BODY_BEFORE_EXTENSION"
  obtain ⟨i, Rk, hRk, ht⟩ :=
    F4OriginalQuadraticExtensionR30.exists_original_quadratic_extension
      sigma f hr D n H QFull hQFull hStable horder chi hchi hinv
  trace "F4_UPPER_STAGE_01_BEFORE_NORMAL_ALIAS"
  let tau := (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation
  trace "F4_UPPER_STAGE_02_BEFORE_EQUIVALENCE_CHOICE"
  let t := ht.some
  trace "F4_UPPER_STAGE_03_BEFORE_COMPLEX_EXTENSION"
  let R : Representation ℂ (Ambient (automorphism sigma (2 * f) hr))
      (Fin chi.realization.degree → ℂ) :=
    CyclicComplexConstituentExtensionR20.extension
      (K := quadraticField)
      (V := LinearMap.range (quadraticPrimitive sigma f hr D n H QFull i).toLinearMap)
      (W := Fin chi.realization.degree → ℂ)
      (automorphism sigma (2 * f) hr) Rk tau chi.realization.representation t
  trace "F4_UPPER_STAGE_04_BEFORE_IRRED_INSTANCE"
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  trace "F4_UPPER_STAGE_05_BEFORE_RESULT_PACKAGING"
  refine ⟨i, Rk, t, hRk, R, rfl,
    CyclicComplexConstituentExtensionR20.extension_irreducible
      (automorphism sigma (2 * f) hr) Rk tau chi.realization.representation t hRk,
    CyclicComplexConstituentExtensionR20.extension_inl
      (automorphism sigma (2 * f) hr) Rk tau chi.realization.representation t hRk, ?_⟩
  trace "F4_UPPER_STAGE_06_BEFORE_COEFFICIENT_QUANTIFIERS"
  intro s hs a
  trace "F4_UPPER_STAGE_07_BEFORE_FIELD_COMPATIBILITY"
  have hcompat : ∀ c : quadraticField,
      s (algebraMap quadraticField ℂ c) =
        algebraMap quadraticField ℂ ((RingEquiv.refl quadraticField) c) := by
    intro c
    change s (c : ℂ) = (c : ℂ)
    exact hs c (F4SqrtTwoCyclotomicFieldR29.adjoin_sqrt_two_le c.property)
  trace "F4_UPPER_STAGE_08_BEFORE_IDENTITY_RETURN"
  have hreturn : ∀ b x,
      (LinearEquiv.refl quadraticField _) (Rk b x) =
        (1 : quadraticField) • Rk b ((LinearEquiv.refl quadraticField _) x) := by
    intro b x
    exact (one_smul quadraticField (Rk b x)).symm
  trace "F4_UPPER_STAGE_09_BEFORE_CHARACTER_RETURN"
  simpa only [map_one, one_mul] using
    CyclicComplexCharacterReturnR20.extension_character_return
      (automorphism sigma (2 * f) hr) Rk tau chi.realization.representation t
      (RingEquiv.refl quadraticField) s hcompat
      (LinearEquiv.refl quadraticField _) (fun _ => 1) hreturn a

end Feit.F4StableQuadraticUpperStageProbeR30
