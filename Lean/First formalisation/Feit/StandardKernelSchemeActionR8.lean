import Feit.SpecialLinearInnerGraphSchemeR8
import Feit.StandardLinearKernelAlgebraicActionR8
import Feit.StandardUnitaryKernelAlgebraicActionR8

/-! Actual finite regular field kernels act on the SL group scheme over
the SAME coefficient extension. The full left matrix and the literal
order-two graph coordinate give a genuine semidirect homomorphism.
No finite Galois automorphism is lifted to algebraic Frobenius. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardKernelSchemeActionR8
open SpecialLinearInnerGraphSchemeR8 FiniteFieldFixedMatricesR3

section Coordinates
variable {G Q H R : Type*} [Group G] [Group Q] [Group H] [Group R]
  (A : Q→*MulAut G) (E : Subgroup (SemidirectProduct G Q A))
  (j : G→*H) (s : E→*R) (B : R→*MulAut H)
  (hs : ∀x : E,∀g,j (A x.val.right g)=B (s x) (j g))

def coordinates : E→*SemidirectProduct H R B where
  toFun x := ⟨j x.val.left,s x⟩
  map_one' := by
    apply SemidirectProduct.ext
    · exact map_one j
    · exact map_one s
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change j (x.val.left*A x.val.right y.val.left)=j x.val.left*B (s x) (j y.val.left)
      rw [map_mul,hs]
    · exact map_mul s x y
end Coordinates

namespace Linear
open StandardLinearKernelAlgebraicActionR8
variable (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem preferred_eq (x : kernel F n p) :
    matrixGraphHom L (Fin n) (graphPart F n p x)=preferredAction F L n p x := by
  change (if x.val.right.1=1 then (1 : MulAut (GeneralLinearGroup (Fin n) L))
    else GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L)=
      (if x.val.right.1=1 then (1 : MulAut (GeneralLinearGroup (Fin n) L))
       else MatrixGraphFrobeniusR3.inverseTranspose)
  split_ifs <;> rfl

def matrixCoordinates : kernel F n p→*SemidirectProduct (GeneralLinearGroup (Fin n) L)
    (Multiplicative (ZMod 2)) (matrixGraphHom L (Fin n)) :=
  coordinates (StandardLinearRegularActionR8.productAction F (Fin n) p) (kernel F n p)
    (unitEmbedding (algebraMap F L)) (graphPart F n p) (matrixGraphHom L (Fin n))
    (fun x g=>by rw [preferred_eq]; exact preferred_square F L n p x g)

def action : kernel F n p→*CategoryTheory.Aut
    (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)) :=
  (SpecialLinearInnerGraphSchemeR8.action L (Fin n)).comp (matrixCoordinates F L n p)

theorem action_element (x : kernel F n p) :
    action F L n p x=innerHom L (Fin n) (unitEmbedding (algebraMap F L) x.val.left)*
      graphHom L (Fin n) x.val.right.1 := rfl
end Linear

namespace Unitary
open StandardUnitaryKernelAlgebraicActionR8 UnitaryPreferredFieldQuotientR8
open CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F=p^f) (e : K→+*L)

include hq in
private theorem involution_square : (prime F K hquad p^f)*(prime F K hquad p^f)=1 := by
  have hh := pow_orderOf_eq_one (prime F K hquad p^f)
  rw [graph_order F K hquad p f hq,pow_two] at hh
  exact hh

include hq in
private theorem involution_ne_one : prime F K hquad p^f≠1 := by
  intro hh
  have ho := graph_order F K hquad p f hq
  rw [hh,orderOf_one] at ho
  omega

def sign : kernel F K hquad n p f→*Multiplicative (ZMod 2) :=
  (BinaryInvolutionActionR8.action (prime F K hquad p^f)
    (involution_square F K hquad p f hq) (involution_ne_one F K hquad p f hq)
    (Multiplicative.ofAdd (1:ZMod 2)) (by decide)).comp (graphPart F K hquad n p f)

theorem sign_apply (x : kernel F K hquad n p f) :
    sign F K hquad n p f hq x=if x.val.right=1 then 1 else Multiplicative.ofAdd (1:ZMod 2) := rfl

theorem preferred_eq (x : kernel F K hquad n p f) :
    matrixGraphHom L (Fin n) (sign F K hquad n p f hq x)=
      preferredAction F K L hquad n p f hq x := by
  rw [sign_apply,preferredAction_apply]
  split_ifs
  · exact map_one _
  · apply MulEquiv.ext
    intro g
    change (if Multiplicative.ofAdd (1:ZMod 2)=1 then g else
      GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L g)=MatrixGraphFrobeniusR3.inverseTranspose g
    rw [if_neg (by decide)]
    rfl

def matrixCoordinates : kernel F K hquad n p f→*SemidirectProduct
    (GeneralLinearGroup (Fin n) L) (Multiplicative (ZMod 2)) (matrixGraphHom L (Fin n)) :=
  coordinates (StandardUnitaryRegularActionR8.regularAction F K hquad n p) (kernel F K hquad n p f)
    (embedding F K L hquad n e) (sign F K hquad n p f hq) (matrixGraphHom L (Fin n))
    (fun x g=>by rw [preferred_eq]; exact preferred_square F K L hquad n p f hq e x g)

def action : kernel F K hquad n p f→*CategoryTheory.Aut
    (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)) :=
  (SpecialLinearInnerGraphSchemeR8.action L (Fin n)).comp (matrixCoordinates F K L hquad n p f hq e)

theorem action_element (x : kernel F K hquad n p f) :
    action F K L hquad n p f hq e x=
      innerHom L (Fin n) (unitEmbedding e x.val.left.val)*
        graphHom L (Fin n) (sign F K hquad n p f hq x) := rfl
end Unitary
end Feit.StandardKernelSchemeActionR8
