import Feit.F4OriginalRationalPrimitiveR30
import Feit.CyclicComplexCharacterReturnR20

/-! The actual nonstable principal constituent has the field subgroup as
inertia and one extension with rational character values. The extension is
the scalar extension of the rational primitive-range construction, transported
to the prescribed original realization before any coefficient automorphism. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalNonstableUpperR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open F4OriginalRationalPrimitiveR30 CyclicAutomorphismAmbient

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)

include H QFull hQFull in
theorem exists_nonstable_upper
    (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)
    (chi : Irr (fixed sigma (2 * f))) (hchi : Principal sigma f hr D chi)
    (hnot : ¬ ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    (CyclicCharacterStabilizerR12.stabilizer (automorphism sigma (2 * f) hr) chi).map
      (Subgroup.zpowers (automorphism sigma (2 * f) hr)).subtype =
        Subgroup.zpowers (automorphism sigma (2 * f) hr ^ 2) ∧
    ∃ R : Representation ℂ (Ambient (automorphism sigma (2 * f) hr ^ 2))
        (Fin chi.realization.degree → ℂ),
      IsIrreducible R ∧
      (∀ g, R (SemidirectProduct.inl g) = chi.realization.representation g) ∧
      ∀ (s : ℂ ≃+* ℂ) a, s (R.character a) = R.character a := by
  refine ⟨F4OriginalSquareActionR30.nonstable_inertia_image
    sigma f hr D n H chi hchi hnot, ?_⟩
  obtain ⟨i, RQ, _, hRQ, ht⟩ :=
    exists_original_rational_square_extension sigma f hr D n H QFull hQFull horder chi hchi
  let tau := (rationalPrimitive sigma f hr D n H QFull i).range.toRepresentation
  let t := ht.some
  let R := CyclicComplexConstituentExtensionR20.extension
    (automorphism sigma (2 * f) hr ^ 2) RQ tau chi.realization.representation t
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  refine ⟨R, CyclicComplexConstituentExtensionR20.extension_irreducible
    (automorphism sigma (2 * f) hr ^ 2) RQ tau chi.realization.representation t hRQ,
    CyclicComplexConstituentExtensionR20.extension_inl
      (automorphism sigma (2 * f) hr ^ 2) RQ tau chi.realization.representation t hRQ, ?_⟩
  intro s a
  have hcompat : ∀ c : ℚ,
      s (algebraMap ℚ ℂ c) = algebraMap ℚ ℂ ((RingEquiv.refl ℚ) c) := by
    intro c
    exact map_ratCast s c
  have hreturn : ∀ b x,
      (LinearEquiv.refl ℚ _) (RQ b x) =
        (1 : ℚ) • RQ b ((LinearEquiv.refl ℚ _) x) := by
    intro b x
    exact (one_smul ℚ (RQ b x)).symm
  simpa only [map_one, one_mul] using
    CyclicComplexCharacterReturnR20.extension_character_return
      (automorphism sigma (2 * f) hr ^ 2) RQ tau chi.realization.representation t
      (RingEquiv.refl ℚ) s hcompat (LinearEquiv.refl ℚ _) (fun _ => 1) hreturn a

end Feit.F4OriginalNonstableUpperR30
