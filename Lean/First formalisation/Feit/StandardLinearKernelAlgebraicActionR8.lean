import Feit.RegularKernelAlgebraicActionR8
import Feit.StandardLinearRegularMatrixR8
import Feit.StandardLinearRegularPreferredR8

/-! The actual regular GL field kernel acts on GL over the SAME coefficient
extension. Its full left matrix remains in the literal action formula. -/
noncomputable section
open scoped Classical
namespace Feit.StandardLinearKernelAlgebraicActionR8
open Matrix FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
variable (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

abbrev kernel := (StandardLinearRegularPreferredR8.fieldProjection F n p).ker

def graphPart : kernel F n p→*Multiplicative (ZMod 2) :=
  (MonoidHom.fst (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)).comp
    ((StandardLinearRegularPreferredR8.right F n p).comp (kernel F n p).subtype)

def preferredAction : kernel F n p→*MulAut (GeneralLinearGroup (Fin n) L) :=
  (StandardLinearRegularActionR8.graphHom L (Fin n)).comp (graphPart F n p)

theorem preferred_square (x : kernel F n p) (g : GeneralLinearGroup (Fin n) F) :
    unitEmbedding (algebraMap F L)
      (StandardLinearRegularActionR8.productAction F (Fin n) p x.val.right g)=
        preferredAction F L n p x (unitEmbedding (algebraMap F L) g) := by
  have hx : x.val.right.2=1 := x.property
  change unitEmbedding (algebraMap F L)
    ((StandardLinearRegularActionR8.graphHom F (Fin n) x.val.right.1*
      StandardLinearRegularActionR8.coefficientsHom F (Fin n) p x.val.right.2) g)=_
  rw [hx,map_one,mul_one]
  rcases LinearGraphFieldWordsR6.graph_coordinate_cases x.val.right.1 with hb|hb
  · change unitEmbedding (algebraMap F L) (StandardLinearRegularActionR8.graphHom F (Fin n) x.val.right.1 g)=
      StandardLinearRegularActionR8.graphHom L (Fin n) x.val.right.1 (unitEmbedding (algebraMap F L) g)
    rw [hb,map_one,map_one]
    rfl
  · change unitEmbedding (algebraMap F L) (StandardLinearRegularActionR8.graphHom F (Fin n) x.val.right.1 g)=
      StandardLinearRegularActionR8.graphHom L (Fin n) x.val.right.1 (unitEmbedding (algebraMap F L) g)
    rw [hb]
    simp only [StandardLinearRegularActionR8.graphHom,
      show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,ite_false]
    apply Units.ext
    rfl

def action : kernel F n p→*MulAut (GeneralLinearGroup (Fin n) L) :=
  RegularKernelAlgebraicActionR8.action
    (StandardLinearRegularActionR8.productAction F (Fin n) p) (kernel F n p)
    (unitEmbedding (algebraMap F L)) (preferredAction F L n p) (preferred_square F L n p)

theorem action_apply (x : kernel F n p) (g : GeneralLinearGroup (Fin n) L) :
    action F L n p x g=unitEmbedding (algebraMap F L) x.val.left*
      StandardLinearRegularActionR8.graphHom L (Fin n) x.val.right.1 g*
        (unitEmbedding (algebraMap F L) x.val.left)⁻¹ := rfl

theorem inclusion_square (x : kernel F n p) (g : GeneralLinearGroup (Fin n) F) :
    action F L n p x (unitEmbedding (algebraMap F L) g)=
      unitEmbedding (algebraMap F L) (StandardLinearRegularMatrixR8.regularGAction F n p x.val g) :=
  RegularKernelAlgebraicActionR8.inclusion_square _ _ _ _ _ x g

theorem action_regular (g : GeneralLinearGroup (Fin n) F) :
    action F L n p ⟨StandardLinearRegularExtensionR8.regular F n p g,rfl⟩=
      MulAut.conj (unitEmbedding (algebraMap F L) g) := by
  apply RegularKernelAlgebraicActionR8.action_regular
  change StandardLinearRegularActionR8.graphHom L (Fin n) 1=1
  exact map_one _

end Feit.StandardLinearKernelAlgebraicActionR8
