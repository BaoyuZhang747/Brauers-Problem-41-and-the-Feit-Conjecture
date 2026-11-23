import Feit.F4OriginalQuadraticExtensionR30
import Feit.CyclicComplexFixedModelR30

/-! One actual quadratic-field model gives the prescribed stable upper
extension before every coefficient automorphism fixing the common eighth
cyclotomic field. The k-model and its exact scalar-extension comparison
remain visible, rather than inferred from character fixedness. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalStableQuadraticUpperR30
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
  obtain ⟨i, Rk, hRk, ht⟩ :=
    F4OriginalQuadraticExtensionR30.exists_original_quadratic_extension
      sigma f hr D n H QFull hQFull hStable horder chi hchi hinv
  let tau := (quadraticPrimitive sigma f hr D n H QFull i).range.toRepresentation
  let t := ht.some
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  have hK : ∀ c : quadraticField, algebraMap quadraticField ℂ c ∈
      (cyclotomicField 8 : Set ℂ) := by
    intro c
    change (c : ℂ) ∈ cyclotomicField 8
    exact F4SqrtTwoCyclotomicFieldR29.adjoin_sqrt_two_le c.property
  obtain ⟨R, hRmodel, hirr, hRnormal, hRfixed⟩ :=
    @CyclicComplexFixedModelR30.exists_extension
      quadraticField (fixed sigma (2 * f))
      (quadraticPrimitive sigma f hr D n H QFull i).range.toSubmodule
      (Fin chi.realization.degree → ℂ)
      inferInstance inferInstance inferInstance
      (Submodule.addCommGroup (quadraticPrimitive sigma f hr D n H QFull i).range.toSubmodule)
      (Submodule.module (quadraticPrimitive sigma f hr D n H QFull i).range.toSubmodule)
      inferInstance inferInstance inferInstance
      (automorphism sigma (2 * f) hr) Rk tau chi.realization.representation t
      inferInstance hRk (cyclotomicField 8 : Set ℂ) hK
  exact ⟨i, Rk, t, hRk, R, hRmodel, hirr, hRnormal, hRfixed⟩

end Feit.F4OriginalStableQuadraticUpperR30
