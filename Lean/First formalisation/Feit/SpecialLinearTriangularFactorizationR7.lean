import Feit.SpecialLinearStrictEntriesR6

/-! The actual determinant-one triangular matrices have natural, unique strict
and diagonal factors over every commutative ring. This is the point-level
factorization used for the subsequent scheme isomorphism, not a claim of
unipotent-radical maximality or geometric Levi recognition. -/

noncomputable section
namespace Feit.SpecialLinearTriangularFactorizationR7
open SpecialLinearWeightedTriangularR6 SpecialLinearWeightBlocksR6
open SpecialLinearStrictEntriesR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def factorEquiv : strictKernel I w A × specialCentralizer I w A ≃
    specialTriangularGroup I w A where
  toFun x := x.1.val * inclusion I w A x.2
  invFun g := (strictPart I w A g, projection I w A g)
  left_inv x := by
    obtain ⟨hc,hu⟩ := factor_unique I w A
      (x.1.val * inclusion I w A x.2) x.1 x.2 rfl
    exact Prod.ext hu.symm hc.symm
  right_inv := strict_diagonal_factor I w A

theorem factorEquiv_apply (u : strictKernel I w A) (c : specialCentralizer I w A) :
    factorEquiv I w A (u,c)=u.val * inclusion I w A c := rfl

theorem factorEquiv_symm (g : specialTriangularGroup I w A) :
    (factorEquiv I w A).symm g=(strictPart I w A g,projection I w A g) := rfl

theorem projection_factor (u : strictKernel I w A) (c : specialCentralizer I w A) :
    projection I w A (factorEquiv I w A (u,c))=c := by
  change projection I w A (u.val * inclusion I w A c)=c
  rw [map_mul,u.property,projection_inclusion,one_mul]

variable {A} {B : Type*} [CommRing B]

theorem strictPart_natural (f : A →+* B) (g : specialTriangularGroup I w A) :
    kernelMap I w f (strictPart I w A g)=
      strictPart I w B (SpecialLinearWeightedTriangularR6.specialMap I w f g) := by
  apply Subtype.ext
  change SpecialLinearWeightedTriangularR6.specialMap I w f
    (g * (inclusion I w A (projection I w A g))⁻¹)=
      SpecialLinearWeightedTriangularR6.specialMap I w f g *
        (inclusion I w B (projection I w B
          (SpecialLinearWeightedTriangularR6.specialMap I w f g)))⁻¹
  rw [map_mul,map_inv,inclusion_natural,projection_natural]

theorem factorEquiv_natural (f : A →+* B)
    (x : strictKernel I w A × specialCentralizer I w A) :
    SpecialLinearWeightedTriangularR6.specialMap I w f (factorEquiv I w A x)=
      factorEquiv I w B (kernelMap I w f x.1,
        SpecialLinearWeightBlocksR6.specialMap I w f x.2) := by
  change SpecialLinearWeightedTriangularR6.specialMap I w f
    (x.1.val * inclusion I w A x.2)=_
  rw [map_mul,inclusion_natural]
  rfl

theorem factorEquiv_symm_natural (f : A →+* B) (g : specialTriangularGroup I w A) :
    (factorEquiv I w B).symm (SpecialLinearWeightedTriangularR6.specialMap I w f g)=
      (kernelMap I w f ((factorEquiv I w A).symm g).1,
        SpecialLinearWeightBlocksR6.specialMap I w f ((factorEquiv I w A).symm g).2) := by
  exact Prod.ext (strictPart_natural I w f g).symm (projection_natural I w f g)

end Feit.SpecialLinearTriangularFactorizationR7
