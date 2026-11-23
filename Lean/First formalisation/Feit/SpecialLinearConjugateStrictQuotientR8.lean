import Feit.SpecialLinearStrictQuotientR8
import Feit.SpecialLinearStrictPolynomialSchemeR8
import Feit.SpecialLinearConjugateAmbientSchemeR8
import Feit.HomogeneousQuotientAutomorphismsR8

/-! The actual strict weighted subgroup with its Cp-conjugated ambient SL
inclusion and genuine homogeneous quotient. The source subgroup scheme is
unchanged; its closed embedding and every base-algebra matrix are conjugated.
The quotient comparison is an actual scheme isomorphism, not a finite coset
bijection. Only the already registered universal quotient existence remains. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateStrictQuotientR8
open SpecialLinearStrictAlgebraicR8 AlgebraicHomogeneousQuotientStatementR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (C : GeneralLinearGroup I K)

def inclusion : strictGroup K I w ⟶ ambientGroup K I :=
  SpecialLinearStrictAlgebraicR8.inclusion K I w ≫
    (SpecialLinearInnerSchemeR8.schemeIso K I C).hom

theorem inclusion_hom : (inclusion K I w C).hom.hom=
    (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom ≫
      (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w C).hom.hom.left := by
  letI := SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion K I w
  change IsClosedImmersion ((SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom.left ≫
    (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom.left)
  infer_instance

theorem inclusion_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (strictGroup K I w).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (x ≫ (inclusion K I w C).hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A
        (GeneralLinearInnerSchemeR7.baseMatrix K I C A)
        (SpecialLinearStrictPolynomialR8.underlying I w A
          (SpecialLinearStrictSchemeR6.pointEquiv K I w A x)) := by
  rw [inclusion_hom,←Category.assoc,SpecialLinearConjugateAmbientSchemeR8.inner_point,
    SpecialLinearStrictPolynomialSchemeR8.inclusion_point]

theorem inclusion_point_toGL (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (strictGroup K I w).X) :
    SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (x ≫ (inclusion K I w C).hom.hom))=
      GeneralLinearInnerSchemeR7.baseMatrix K I C A*
        SpecialLinearGroup.toGL (SpecialLinearStrictPolynomialR8.underlying I w A
          (SpecialLinearStrictSchemeR6.pointEquiv K I w A x))*
        (GeneralLinearInnerSchemeR7.baseMatrix K I C A)⁻¹ := by
  rw [inclusion_point,SpecialLinearConjugateCoordinatesR7.conjugation_toGL]

theorem nonempty_quotient (hQuotient : Statement K) :
    Nonempty (QuotientData K (ambientGroup K I) (strictGroup K I w) (inclusion K I w C)) :=
  hQuotient (ambientGroup K I) (strictGroup K I w) (inclusion K I w C)
    (ambient_locallyOfFiniteType K I) (ambient_quasiCompact K I) (ambient_isAffine K I)
    (strict_locallyOfFiniteType K I w) (strict_quasiCompact K I w)
    (inclusion_isClosedImmersion K I w C)

def quotientData (hQuotient : Statement K) :
    QuotientData K (ambientGroup K I) (strictGroup K I w) (inclusion K I w C) :=
  Classical.choice (nonempty_quotient K I w C hQuotient)

theorem subgroup_square :
    SpecialLinearStrictAlgebraicR8.inclusion K I w ≫
      (SpecialLinearInnerSchemeR8.schemeIso K I C).hom=
    (Iso.refl (strictGroup K I w)).hom ≫ inclusion K I w C := by
  rw [Iso.refl_hom,Category.id_comp]
  rfl

/-- The comparison and its quotient square are constructed together. This
keeps the checked square available without reducing the concrete quotient
isomorphism through its categorical implementation. -/
opaque quotientComparison (hQuotient : Statement K) :
    { E : (SpecialLinearStrictQuotientR8.quotientData K I w hQuotient).quotient ≅
        (quotientData K I w C hQuotient).quotient //
      (SpecialLinearStrictQuotientR8.quotientData K I w hQuotient).quotientMap ≫ E.hom=
        (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom ≫
          (quotientData K I w C hQuotient).quotientMap } :=
  ⟨HomogeneousQuotientAutomorphismsR8.quotientIso K
      (SpecialLinearStrictQuotientR8.quotientData K I w hQuotient)
      (quotientData K I w C hQuotient) (SpecialLinearInnerSchemeR8.schemeIso K I C)
      (Iso.refl _) (subgroup_square K I w C),
    HomogeneousQuotientAutomorphismsR8.quotientIso_square K
      (SpecialLinearStrictQuotientR8.quotientData K I w hQuotient)
      (quotientData K I w C hQuotient) (SpecialLinearInnerSchemeR8.schemeIso K I C)
      (Iso.refl _) (subgroup_square K I w C)⟩

abbrev quotientIso (hQuotient : Statement K) :
    (SpecialLinearStrictQuotientR8.quotientData K I w hQuotient).quotient ≅
      (quotientData K I w C hQuotient).quotient :=
  (quotientComparison K I w C hQuotient).val

theorem quotientIso_square (hQuotient : Statement K) :
    (SpecialLinearStrictQuotientR8.quotientData K I w hQuotient).quotientMap ≫
      (quotientComparison K I w C hQuotient).val.hom=
      (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom ≫
        (quotientData K I w C hQuotient).quotientMap :=
  (quotientComparison K I w C hQuotient).property

theorem quotientIso_point (hQuotient : Statement K)
    (T : Over (Spec (CommRingCat.of K))) (g : T ⟶ (ambientGroup K I).X) :
    (g ≫ (SpecialLinearStrictQuotientR8.quotientData K I w hQuotient).quotientMap) ≫
      (quotientComparison K I w C hQuotient).val.hom=
      (g ≫ (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom) ≫
        (quotientData K I w C hQuotient).quotientMap := by
  rw [Category.assoc,quotientIso_square,←Category.assoc]

end Feit.SpecialLinearConjugateStrictQuotientR8
