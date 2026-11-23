import Feit.GroupSchemeIntersectionR8
import Feit.SpecialLinearStrictPolynomialSchemeR8

/-! Full all-algebra matrix interpretation of the actual scheme intersection
of two strict weighted subgroups. Every commutative test algebra is retained;
this is not a reduced or geometric-point intersection. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearStrictIntersectionPointsR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearAmbientSchemeR6
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
variable (w v : I → ℤ) (A : CommAlgCat.{u} K)
local notation "S" => (algSpec (CommRingCat.of K)).obj (op A)

theorem strict_factor_iff (g : S ⟶ (ambientGroup K I).X) :
    (∃ x : S ⟶ (strictGroup K I w).X, x ≫ (inclusion K I w).hom.hom=g) ↔
      ∀ i j,w i≤w j → (ambientPointEquiv K I A g).val i j=(1 : Matrix I I A) i j := by
  constructor
  · rintro ⟨x,rfl⟩ i j hij
    rw [SpecialLinearStrictPolynomialSchemeR8.inclusion_point]
    exact SpecialLinearStrictEntriesR6.kernel_entry I w A
      (SpecialLinearStrictSchemeR6.pointEquiv K I w A x) i j hij
  · intro hg
    let u := SpecialLinearStrictPolynomialR8.ofEntries I w A
      (ambientPointEquiv K I A g) hg
    refine ⟨(SpecialLinearStrictSchemeR6.pointEquiv K I w A).symm u,?_⟩
    apply (ambientPointEquiv K I A).injective
    rw [SpecialLinearStrictPolynomialSchemeR8.inclusion_point,MulEquiv.apply_symm_apply]
    rfl

theorem intersection_factor_iff (g : S ⟶ (ambientGroup K I).X) :
    (∃! x : S ⟶ (GroupSchemeIntersectionR8.group K
      (inclusion K I w) (inclusion K I v)).X,
      x ≫ (GroupSchemeIntersectionR8.inclusion K
        (inclusion K I w) (inclusion K I v)).hom.hom=g) ↔
    (∀ i j,w i≤w j → (ambientPointEquiv K I A g).val i j=(1 : Matrix I I A) i j) ∧
    (∀ i j,v i≤v j → (ambientPointEquiv K I A g).val i j=(1 : Matrix I I A) i j) := by
  rw [←GroupSchemeIntersectionR8.factorization_iff K
    (inclusion K I w) (inclusion K I v)
    (inclusion_isClosedImmersion K I w) (inclusion_isClosedImmersion K I v)]
  exact and_congr (strict_factor_iff K I w A g) (strict_factor_iff K I v A g)
end Feit.SpecialLinearStrictIntersectionPointsR8
