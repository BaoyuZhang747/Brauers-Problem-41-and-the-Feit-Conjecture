import Feit.GeneralLinearCoordinateAlgebraR6
import Feit.GeneralLinearWeightedTriangularR6
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual GL coordinate algebra modulo forbidden weighted triangular
entries represents precisely the original weighted triangular matrix subgroup
on all commutative base algebras, including nonreduced algebras. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearTriangularCoordinateR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearWeightedTriangularR6

universe u v z
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

/-- The ideal of the actual strictly negative-weight coordinate entries. -/
def equationIdeal : Ideal (CoordinateRing K I) :=
  Ideal.span (Set.range (fun ij : {ij : I×I // w ij.1<w ij.2} => entry K I ij.val.1 ij.val.2))

abbrev TriangularRing := CoordinateRing K I ⧸ equationIdeal K I w

def quotientMap : CoordinateRing K I →ₐ[K] TriangularRing K I w :=
  Ideal.Quotient.mkₐ K (equationIdeal K I w)

theorem quotientMap_entry (i j : I) (hij : w i<w j) :
    quotientMap K I w (entry K I i j)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.subset_span
  exact ⟨⟨(i,j),hij⟩,rfl⟩

variable {A : Type v} [CommRing A] [Algebra K A]

def toTriangular (f : TriangularRing K I w →ₐ[K] A) : triangularGroup I w A :=
  ⟨toMatrix K I (f.comp (quotientMap K I w)),by
    apply (mem_triangularGroup I w A _).mpr
    intro i j hij
    rw [toMatrix_apply,AlgHom.comp_apply,quotientMap_entry K I w i j hij,map_zero]⟩

theorem toTriangular_entry (f : TriangularRing K I w →ₐ[K] A) (i j : I) :
    (toTriangular K I w f).val i j=f (quotientMap K I w (entry K I i j)) :=
  toMatrix_apply K I _ i j

theorem equationIdeal_le_ker (g : triangularGroup I w A) :
    equationIdeal K I w ≤ RingHom.ker (fromMatrix K I g.val).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change fromMatrix K I g.val (entry K I i j)=0
  rw [fromMatrix_entry]
  exact (mem_triangularGroup I w A g.val).mp g.property i j hij

def fromTriangular (g : triangularGroup I w A) : TriangularRing K I w →ₐ[K] A :=
  Ideal.Quotient.liftₐ (equationIdeal K I w) (fromMatrix K I g.val)
    (fun _ ha => equationIdeal_le_ker K I w g ha)

theorem fromTriangular_comp (g : triangularGroup I w A) :
    (fromTriangular K I w g).comp (quotientMap K I w)=fromMatrix K I g.val :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem fromTriangular_entry (g : triangularGroup I w A) (i j : I) :
    fromTriangular K I w g (quotientMap K I w (entry K I i j))=g.val i j := by
  change ((fromTriangular K I w g).comp (quotientMap K I w)) (entry K I i j)=_
  rw [fromTriangular_comp,fromMatrix_entry]

theorem toTriangular_fromTriangular (g : triangularGroup I w A) :
    toTriangular K I w (fromTriangular K I w g)=g := by
  apply Subtype.ext
  change toMatrix K I ((fromTriangular K I w g).comp (quotientMap K I w))=g.val
  rw [fromTriangular_comp,toMatrix_fromMatrix]

theorem fromTriangular_toTriangular (f : TriangularRing K I w →ₐ[K] A) :
    fromTriangular K I w (toTriangular K I w f)=f := by
  apply Ideal.Quotient.algHom_ext
  change (fromTriangular K I w (toTriangular K I w f)).comp (quotientMap K I w)=
    f.comp (quotientMap K I w)
  rw [fromTriangular_comp]
  change fromMatrix K I (toMatrix K I (f.comp (quotientMap K I w)))=_
  exact fromMatrix_toMatrix K I _

/-- The quotient equations represent the actual weighted triangular matrix subgroup. -/
def coordinateEquiv : (TriangularRing K I w →ₐ[K] A) ≃ triangularGroup I w A where
  toFun := toTriangular K I w
  invFun := fromTriangular K I w
  left_inv := fromTriangular_toTriangular K I w
  right_inv := toTriangular_fromTriangular K I w

variable {B : Type z} [CommRing B] [Algebra K B]

theorem toTriangular_comp (f : TriangularRing K I w →ₐ[K] A) (g : A →ₐ[K] B) :
    toTriangular K I w (g.comp f)=
      GeneralLinearWeightedTriangularR6.map I w g.toRingHom (toTriangular K I w f) := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (g.comp f) (quotientMap K I w (entry K I i j))=
    g ((toTriangular K I w f).val i j)
  rw [toTriangular_entry]
  rfl

theorem fromTriangular_map (f : A →ₐ[K] B) (g : triangularGroup I w A) :
    fromTriangular K I w (GeneralLinearWeightedTriangularR6.map I w f.toRingHom g)=
      f.comp (fromTriangular K I w g) := by
  apply (coordinateEquiv K I w).injective
  change toTriangular K I w _=toTriangular K I w _
  rw [toTriangular_fromTriangular,toTriangular_comp,toTriangular_fromTriangular]

end Feit.GeneralLinearTriangularCoordinateR6
