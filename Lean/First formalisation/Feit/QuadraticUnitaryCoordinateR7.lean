import Feit.QuadraticMatrixCoordinateR7
import Feit.QuadraticUnitaryFunctorR7
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! An explicit F-coordinate algebra for the genuine quadratic unitary group.
The relations are the two scalar coordinates of the actual Gram equation.
The universal property is proved on every commutative F-algebra; neither
representability nor a geometric recognition statement is an input. -/

noncomputable section
open scoped TensorProduct BigOperators
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Algebra.TensorProduct.rightAlgebra
namespace Feit.QuadraticUnitaryCoordinateR7
open QuadraticTensorCoordinatesR7 QuadraticMatrixCoordinateR7
open QuadraticSplitUnitaryCoordinatesR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

variable (A : Type*) [CommRing A] [Algebra F A]

def dagger (M : Matrix I I (K ⊗[F] A)) : Matrix I I (K ⊗[F] A) :=
  RingInvolutionUnitaryTransportR7.dagger I (K ⊗[F] A)
    (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv M

def gram (M : Matrix I I (K ⊗[F] A)) : Matrix I I (K ⊗[F] A) :=
  dagger I F K hquad A M * M - 1

variable {A} {B : Type*} [CommRing B] [Algebra F B]

theorem gram_map (f : A →ₐ[F] B) (M : Matrix I I (K ⊗[F] A)) :
    gram I F K hquad B (M.map (Algebra.TensorProduct.map (AlgHom.id F K) f)) =
      (gram I F K hquad A M).map (Algebra.TensorProduct.map (AlgHom.id F K) f) := by
  let k := Algebra.TensorProduct.map (AlgHom.id F K) f
  have hd : dagger I F K hquad B (M.map k) = (dagger I F K hquad A M).map k := by
    ext i j
    exact (QuadraticSplitUnitaryCoordinatesR7.tensorMap_involution F K hquad F A B f (M j i)).symm
  change dagger I F K hquad B (M.map k) * M.map k - 1 =
    k.toRingHom.mapMatrix (dagger I F K hquad A M * M - 1)
  rw [map_sub,map_mul,map_one,hd]
  rfl

/-- A Gram matrix has its actual dagger as a two-sided inverse. -/
def ofGram (M : Matrix I I (K ⊗[F] A))
    (hM : dagger I F K hquad A M * M = 1) : unitary I F K hquad A :=
  ⟨⟨M,dagger I F K hquad A M,mul_eq_one_symm hM,hM⟩,
    (RingInvolutionUnitaryTransportR7.mem_unitary_iff_gram I (K ⊗[F] A)
      (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv _).mpr hM⟩

theorem ofGram_val (M : Matrix I I (K ⊗[F] A))
    (hM : dagger I F K hquad A M * M = 1) : (ofGram I F K hquad M hM).val.val = M := rfl

def equation (ijc : (I × I) × Fin 2) : PolynomialRing I F :=
  coordinate F K hquad (PolynomialRing I F)
    (gram I F K hquad (PolynomialRing I F) (genericMatrix I F K hquad) ijc.1.1 ijc.1.2) ijc.2

def equationIdeal : Ideal (PolynomialRing I F) :=
  Ideal.span (Set.range (equation I F K hquad))

abbrev CoordinateRing := PolynomialRing I F ⧸ equationIdeal I F K hquad

def quotientMap : PolynomialRing I F →ₐ[F] CoordinateRing I F K hquad :=
  Ideal.Quotient.mkₐ F (equationIdeal I F K hquad)

theorem quotient_equation (ijc : (I × I) × Fin 2) :
    quotientMap I F K hquad (equation I F K hquad ijc) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨ijc,rfl⟩

theorem eval_equation (f : PolynomialRing I F →ₐ[F] A) (i j : I) (c : Fin 2) :
    f (equation I F K hquad ((i,j),c)) =
      coordinate F K hquad A (gram I F K hquad A (toMatrix I F K hquad f) i j) c := by
  have h := gram_map I F K hquad f (genericMatrix I F K hquad)
  rw [show toMatrix I F K hquad f =
    (genericMatrix I F K hquad).map (Algebra.TensorProduct.map (AlgHom.id F K) f) from rfl,h]
  exact (coordinate_map F K hquad (PolynomialRing I F) A f _ c).symm

theorem gram_toMatrix_quotient (f : CoordinateRing I F K hquad →ₐ[F] A) :
    gram I F K hquad A (toMatrix I F K hquad (f.comp (quotientMap I F K hquad))) = 0 := by
  ext i j
  apply coordinate_injective F K hquad A
  intro c
  rw [← eval_equation,AlgHom.comp_apply,quotient_equation,map_zero]
  exact (coordinate_zero F K hquad A c).symm

def toPoints (f : CoordinateRing I F K hquad →ₐ[F] A) : unitary I F K hquad A :=
  ofGram I F K hquad (toMatrix I F K hquad (f.comp (quotientMap I F K hquad)))
    (sub_eq_zero.mp (gram_toMatrix_quotient I F K hquad f))

theorem toPoints_val (f : CoordinateRing I F K hquad →ₐ[F] A) :
    (toPoints I F K hquad f).val.val =
      toMatrix I F K hquad (f.comp (quotientMap I F K hquad)) := rfl

theorem equationIdeal_le_ker (g : unitary I F K hquad A) :
    equationIdeal I F K hquad ≤ RingHom.ker (fromMatrix I F K hquad g.val.val).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨⟨i,j⟩,c⟩,rfl⟩
  change fromMatrix I F K hquad g.val.val (equation I F K hquad ((i,j),c)) = 0
  rw [eval_equation,toMatrix_fromMatrix]
  have hg := (RingInvolutionUnitaryTransportR7.mem_unitary_iff_gram I (K ⊗[F] A)
    (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv g.val).mp g.property
  have hz : gram I F K hquad A g.val.val = 0 := sub_eq_zero.mpr hg
  rw [hz]
  exact coordinate_zero F K hquad A c

def fromPoints (g : unitary I F K hquad A) : CoordinateRing I F K hquad →ₐ[F] A :=
  Ideal.Quotient.liftₐ (equationIdeal I F K hquad) (fromMatrix I F K hquad g.val.val)
    (fun _ ha => equationIdeal_le_ker I F K hquad g ha)

theorem fromPoints_comp (g : unitary I F K hquad A) :
    (fromPoints I F K hquad g).comp (quotientMap I F K hquad) = fromMatrix I F K hquad g.val.val :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem toPoints_fromPoints (g : unitary I F K hquad A) :
    toPoints I F K hquad (fromPoints I F K hquad g) = g := by
  apply Subtype.ext
  apply Units.ext
  rw [toPoints_val,fromPoints_comp,toMatrix_fromMatrix]

theorem fromPoints_toPoints (f : CoordinateRing I F K hquad →ₐ[F] A) :
    fromPoints I F K hquad (toPoints I F K hquad f) = f := by
  apply Ideal.Quotient.algHom_ext
  change (fromPoints I F K hquad (toPoints I F K hquad f)).comp (quotientMap I F K hquad) =
    f.comp (quotientMap I F K hquad)
  rw [fromPoints_comp,toPoints_val,fromMatrix_toMatrix]

/-- Explicit polynomial equations represent the actual F-unitary points. -/
def coordinateEquiv : (CoordinateRing I F K hquad →ₐ[F] A) ≃ unitary I F K hquad A where
  toFun := toPoints I F K hquad
  invFun := fromPoints I F K hquad
  left_inv := fromPoints_toPoints I F K hquad
  right_inv := toPoints_fromPoints I F K hquad

theorem toPoints_comp (f : CoordinateRing I F K hquad →ₐ[F] A) (g : A →ₐ[F] B) :
    toPoints I F K hquad (g.comp f) =
      QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B g (toPoints I F K hquad f) := by
  apply Subtype.ext
  apply Units.ext
  change toMatrix I F K hquad ((g.comp f).comp (quotientMap I F K hquad)) = _
  rw [AlgHom.comp_assoc,toMatrix_comp]
  rfl

end Feit.QuadraticUnitaryCoordinateR7
