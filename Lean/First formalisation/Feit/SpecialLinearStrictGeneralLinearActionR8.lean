import Feit.SpecialLinearStrictPolynomialR8
import Feit.SpecialLinearConjugateCoordinatesR7

/-! The full GL equality-weight centralizer acts on the actual strict
determinant-one kernel over every commutative ring. The action retains the
literal conjugating matrix; no determinant-one hypothesis on it is needed. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictGeneralLinearActionR8
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
open SpecialLinearStrictPolynomialR8 GeneralLinearWeightCentralizerR6
universe u
variable (I : Type u) [Fintype I] [DecidableEq I] (w : I→ℤ)
  (A : Type u) [CommRing A]

def transform (h : centralizer I w A) (g : strictKernel I w A) : strictKernel I w A :=
  ofEntries I w A
    (SpecialLinearConjugateCoordinatesR7.conjugation I A h.val (underlying I w A g)) (by
      intro i j hij
      let ht := GeneralLinearWeightedTriangularR6.inclusion I w A h
      let gt := specialInclusion I w A g.val
      have hg : GeneralLinearWeightedTriangularR6.projection I w A gt=1 := by
        change GeneralLinearWeightedTriangularR6.projection I w A
          (specialInclusion I w A g.val)=1
        rw [←projection_toGL,g.property,map_one]
      have hk : ht*gt*ht⁻¹∈GeneralLinearWeightedTriangularR6.strictKernel I w A := by
        change GeneralLinearWeightedTriangularR6.projection I w A (ht*gt*ht⁻¹)=1
        rw [map_mul,map_mul,map_inv,hg,mul_one,mul_inv_cancel]
      exact sub_eq_zero.mp
        (GeneralLinearWeightedTriangularR6.strict_entries I w A ⟨ht*gt*ht⁻¹,hk⟩ i j hij))

theorem transform_val (h : centralizer I w A) (g : strictKernel I w A) :
    underlying I w A (transform I w A h g)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A h.val (underlying I w A g) := rfl

theorem transform_toGL (h : centralizer I w A) (g : strictKernel I w A) :
    SpecialLinearGroup.toGL (underlying I w A (transform I w A h g))=
      h.val*SpecialLinearGroup.toGL (underlying I w A g)*h.val⁻¹ :=
  SpecialLinearConjugateCoordinatesR7.conjugation_toGL I A h.val _

def automorphism (h : centralizer I w A) : MulAut (strictKernel I w A) where
  toFun := transform I w A h
  invFun := transform I w A h⁻¹
  left_inv g := by
    apply underlying_injective I w A
    apply SpecialLinearGroup.toGL_injective
    rw [transform_toGL,transform_toGL]
    change h.val⁻¹*(h.val*SpecialLinearGroup.toGL (underlying I w A g)*h.val⁻¹)*(h.val⁻¹)⁻¹=_
    group
  right_inv g := by
    apply underlying_injective I w A
    apply SpecialLinearGroup.toGL_injective
    rw [transform_toGL,transform_toGL]
    change h.val*(h.val⁻¹*SpecialLinearGroup.toGL (underlying I w A g)*(h.val⁻¹)⁻¹)*h.val⁻¹=_
    group
  map_mul' g k := by
    apply underlying_injective I w A
    rw [transform_val,map_mul,map_mul]
    rfl

theorem transform_natural {B : Type u} [CommRing B] (f : A→+*B)
    (h : centralizer I w A) (g : strictKernel I w A) :
    kernelMap I w f (transform I w A h g)=
      transform I w B (GeneralLinearWeightCentralizerR6.map I w f h) (kernelMap I w f g) := by
  apply underlying_injective I w B
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (SpecialLinearGroup.map f
    (underlying I w A (transform I w A h g)))=_
  rw [SpecialLinearConjugateCoordinatesR7.toGL_map,transform_toGL,transform_toGL,
    map_mul,map_mul,map_inv]
  apply Units.ext
  rfl

end Feit.SpecialLinearStrictGeneralLinearActionR8
