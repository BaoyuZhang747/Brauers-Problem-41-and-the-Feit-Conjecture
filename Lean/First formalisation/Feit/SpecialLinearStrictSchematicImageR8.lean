import Feit.SpecialLinearStrictCoordinateWordR8
import Feit.AffineSchemeInjectiveImageR8

/-! The scheme-theoretic image of the actual polynomial word on the strict
weighted subgroup is the specified signed/permuted strict subgroup. This
follows from the injective coordinate map and the literal closed inclusion;
it is not an inference from pointwise inclusion or geometric points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictSchematicImageR8
open SpecialLinearStrictPolynomialR8 SpecialLinearStrictAlgebraicR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p] (w : I → ℤ)

theorem word_appTop_injective (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    Function.Injective (SpecialLinearStrictPolynomialSchemeR8.word K I p w r b e).hom.hom.left.appTop := by
  rw [SpecialLinearStrictCoordinateWordR8.word_underlying]
  exact AffineSchemeInjectiveImageR8.spec_appTop_injective _
    (SpecialLinearStrictCoordinateWordR8.pullback_injective K I p w r b e)

theorem word_ker (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    (SpecialLinearStrictPolynomialSchemeR8.word K I p w r b e).hom.hom.left.ker=⊥ := by
  letI := strict_isAffine K I (targetWeight I w b e)
  exact AffineSchemeInjectiveImageR8.ker_eq_bot_of_appTop_injective _
    (word_appTop_injective K I p w r b e)

theorem ambient_kernel_eq (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    ((inclusion K I w).hom.hom.left ≫
      (SpecialLinearPolynomialSchemeR8.word K I p r b e).hom.hom.left).ker=
      (inclusion K I (targetWeight I w b e)).hom.hom.left.ker := by
  letI := ambient_isAffine K I
  have hs := congrArg (fun f : strictGroup K I w ⟶ ambientGroup K I => f.hom.hom.left)
    (SpecialLinearStrictPolynomialSchemeR8.inclusion_square K I p w r b e)
  change (inclusion K I w).hom.hom.left ≫
    (SpecialLinearPolynomialSchemeR8.word K I p r b e).hom.hom.left=
    (SpecialLinearStrictPolynomialSchemeR8.word K I p w r b e).hom.hom.left ≫
      (inclusion K I (targetWeight I w b e)).hom.hom.left at hs
  rw [hs]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (word_appTop_injective K I p w r b e)

theorem ambient_image_eq (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    ((inclusion K I w).hom.hom.left ≫
      (SpecialLinearPolynomialSchemeR8.word K I p r b e).hom.hom.left).image=
      (inclusion K I (targetWeight I w b e)).hom.hom.left.image :=
  congrArg (fun J=>J.subscheme) (ambient_kernel_eq K I p w r b e)

/-- The actual scheme-theoretic image is isomorphic to the specified target
strict subgroup via its already proved closed immersion. -/
def imageIso (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    ((inclusion K I w).hom.hom.left ≫
      (SpecialLinearPolynomialSchemeR8.word K I p r b e).hom.hom.left).image ≅
      (strictGroup K I (targetWeight I w b e)).X.left := by
  letI := inclusion_isClosedImmersion K I (targetWeight I w b e)
  exact eqToIso (ambient_image_eq K I p w r b e) ≪≫
    (asIso (inclusion K I (targetWeight I w b e)).hom.hom.left.toImage).symm

end Feit.SpecialLinearStrictSchematicImageR8
