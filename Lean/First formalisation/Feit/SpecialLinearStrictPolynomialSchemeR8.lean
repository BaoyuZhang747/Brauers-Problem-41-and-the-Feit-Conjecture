import Feit.SpecialLinearStrictPolynomialR8
import Feit.SpecialLinearStrictNaturalMapR8
import Feit.SpecialLinearPolynomialSchemeR8
import Feit.SpecialLinearStrictAlgebraicR8

/-! Polynomial Frobenius/graph/permutation words induce genuine morphisms
between the specified strict weighted subgroup schemes, with their literal
ambient square. This does not identify the target with a schematic image. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictPolynomialSchemeR8
open SpecialLinearStrictPolynomialR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p] (w : I → ℤ)

def word (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    SpecialLinearStrictSchemeR6.kernelGroup K I w ⟶
      SpecialLinearStrictSchemeR6.kernelGroup K I (targetWeight I w b e) :=
  SpecialLinearStrictNaturalMapR8.schemeMap K I w (targetWeight I w b e)
    (fun A _ _=>SpecialLinearStrictPolynomialR8.word I K p w r b e A)
    (fun A B _ _ _ _ f g=>word_natural I K p w r b e A B f g)

theorem word_point (r : ℕ) (b : Bool) (e : Equiv.Perm I) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) :
    SpecialLinearStrictSchemeR6.pointEquiv K I (targetWeight I w b e) A
      (x ≫ (word K I p w r b e).hom.hom)=
      SpecialLinearStrictPolynomialR8.word I K p w r b e A
        (SpecialLinearStrictSchemeR6.pointEquiv K I w A x) :=
  SpecialLinearStrictNaturalMapR8.schemeMap_point K I w (targetWeight I w b e) _ _ A x

theorem inclusion_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (x ≫ (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom)=
      underlying I w A (SpecialLinearStrictSchemeR6.pointEquiv K I w A x) := by
  simp only [SpecialLinearStrictAlgebraicR8.inclusion,Grp.comp_hom_hom,←Category.assoc]
  rw [SpecialLinearTriangularAmbientR6.ambientPointEquiv_inclusion,
    SpecialLinearStrictSchemeR6.inclusion_point] <;> rfl

theorem inclusion_square (r : ℕ) (b : Bool) (e : Equiv.Perm I) :
    SpecialLinearStrictAlgebraicR8.inclusion K I w ≫ SpecialLinearPolynomialSchemeR8.word K I p r b e=
      word K I p w r b e ≫ SpecialLinearStrictAlgebraicR8.inclusion K I (targetWeight I w b e) := by
  apply Grp.hom_ext
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I
    (CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w))).injective
  let A := CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w)
  have hh (B : CommAlgCat.{u} K)
      (x : (algSpec (CommRingCat.of K)).obj (op B) ⟶
        (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) :
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I B
        (x ≫ (SpecialLinearStrictAlgebraicR8.inclusion K I w ≫
          SpecialLinearPolynomialSchemeR8.word K I p r b e).hom.hom)=
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I B
        (x ≫ (word K I p w r b e ≫
          SpecialLinearStrictAlgebraicR8.inclusion K I (targetWeight I w b e)).hom.hom) := by
    simp only [Grp.comp_hom_hom,←Category.assoc]
    rw [SpecialLinearPolynomialSchemeR8.word_point,inclusion_point,inclusion_point,word_point]
    exact (SpecialLinearStrictPolynomialR8.word_val I K p w r b e B _).symm
  simpa only [Category.id_comp] using hh A (𝟙 _)

end Feit.SpecialLinearStrictPolynomialSchemeR8
