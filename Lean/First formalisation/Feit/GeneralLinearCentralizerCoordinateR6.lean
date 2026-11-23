import Feit.GeneralLinearCoordinateAlgebraR6
import Feit.GeneralLinearWeightBlocksR6
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! An explicit representing algebra for the universal Laurent centralizer.
It is the actual GL coordinate algebra modulo its unequal-weight entries.
The natural equivalence is proved against the literal commutation subgroup
on every commutative base algebra, including nonreduced algebras. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerCoordinateR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearWeightCentralizerR6

universe u v z
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

/-- The ideal of the actual off-weight coordinate entries. -/
def equationIdeal : Ideal (CoordinateRing K I) :=
  Ideal.span (Set.range (fun ij : {ij : I×I // w ij.1≠w ij.2} => entry K I ij.val.1 ij.val.2))

abbrev CentralizerRing := CoordinateRing K I ⧸ equationIdeal K I w

def quotientMap : CoordinateRing K I →ₐ[K] CentralizerRing K I w :=
  Ideal.Quotient.mkₐ K (equationIdeal K I w)

theorem quotientMap_entry (i j : I) (hij : w i≠w j) :
    quotientMap K I w (entry K I i j)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.subset_span
  exact ⟨⟨(i,j),hij⟩,rfl⟩

variable {A : Type v} [CommRing A] [Algebra K A]

def toCentralizer (f : CentralizerRing K I w →ₐ[K] A) : centralizer I w A :=
  ⟨toMatrix K I (f.comp (quotientMap K I w)),by
    apply (mem_centralizer I w A _).mpr
    intro i j hij
    rw [toMatrix_apply,AlgHom.comp_apply,quotientMap_entry K I w i j hij,map_zero]⟩

theorem toCentralizer_entry (f : CentralizerRing K I w →ₐ[K] A) (i j : I) :
    (toCentralizer K I w f).val i j=f (quotientMap K I w (entry K I i j)) :=
  toMatrix_apply K I _ i j

theorem equationIdeal_le_ker (g : centralizer I w A) :
    equationIdeal K I w ≤ RingHom.ker (fromMatrix K I g.val).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change fromMatrix K I g.val (entry K I i j)=0
  rw [fromMatrix_entry]
  exact (mem_centralizer I w A g.val).mp g.property i j hij

def fromCentralizer (g : centralizer I w A) : CentralizerRing K I w →ₐ[K] A :=
  Ideal.Quotient.liftₐ (equationIdeal K I w) (fromMatrix K I g.val)
    (fun _ ha => equationIdeal_le_ker K I w g ha)

theorem fromCentralizer_comp (g : centralizer I w A) :
    (fromCentralizer K I w g).comp (quotientMap K I w)=fromMatrix K I g.val :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem fromCentralizer_entry (g : centralizer I w A) (i j : I) :
    fromCentralizer K I w g (quotientMap K I w (entry K I i j))=g.val i j := by
  change ((fromCentralizer K I w g).comp (quotientMap K I w)) (entry K I i j)=_
  rw [fromCentralizer_comp,fromMatrix_entry]

theorem toCentralizer_fromCentralizer (g : centralizer I w A) :
    toCentralizer K I w (fromCentralizer K I w g)=g := by
  apply Subtype.ext
  change toMatrix K I ((fromCentralizer K I w g).comp (quotientMap K I w))=g.val
  rw [fromCentralizer_comp,toMatrix_fromMatrix]

theorem fromCentralizer_toCentralizer (f : CentralizerRing K I w →ₐ[K] A) :
    fromCentralizer K I w (toCentralizer K I w f)=f := by
  apply Ideal.Quotient.algHom_ext
  change (fromCentralizer K I w (toCentralizer K I w f)).comp (quotientMap K I w)=
    f.comp (quotientMap K I w)
  rw [fromCentralizer_comp]
  change fromMatrix K I (toMatrix K I (f.comp (quotientMap K I w)))=_
  exact fromMatrix_toMatrix K I _

/-- The quotient equations represent the actual universal centralizer. -/
def coordinateEquiv : (CentralizerRing K I w →ₐ[K] A) ≃ centralizer I w A where
  toFun := toCentralizer K I w
  invFun := fromCentralizer K I w
  left_inv := fromCentralizer_toCentralizer K I w
  right_inv := toCentralizer_fromCentralizer K I w

variable {B : Type z} [CommRing B] [Algebra K B]

theorem toCentralizer_comp (f : CentralizerRing K I w →ₐ[K] A) (g : A →ₐ[K] B) :
    toCentralizer K I w (g.comp f)=
      GeneralLinearWeightCentralizerR6.map I w g.toRingHom (toCentralizer K I w f) := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (g.comp f) (quotientMap K I w (entry K I i j))=
    g ((toCentralizer K I w f).val i j)
  rw [toCentralizer_entry]
  rfl

theorem fromCentralizer_map (f : A →ₐ[K] B) (g : centralizer I w A) :
    fromCentralizer K I w (GeneralLinearWeightCentralizerR6.map I w f.toRingHom g)=
      f.comp (fromCentralizer K I w g) := by
  apply (coordinateEquiv K I w).injective
  change toCentralizer K I w _=toCentralizer K I w _
  rw [toCentralizer_fromCentralizer,toCentralizer_comp,toCentralizer_fromCentralizer]

end Feit.GeneralLinearCentralizerCoordinateR6
