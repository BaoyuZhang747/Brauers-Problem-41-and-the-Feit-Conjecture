import Feit.SpecialLinearPrimeKernelCompositeR8
import Feit.StandardRegularNormEmbeddingR8
import Feit.StandardRegularPrimeSchemeR8

/-! The full finite semidirect left coordinate realizes the literal
polynomial composition of a coefficient word with a kernel inner/graph
action. Only its finite graph coordinate is compared; no finite-point
faithfulness is used for equality of scheme morphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.StandardRegularMixedSchemeR8
open SpecialLinearInnerGraphSchemeR8 FiniteFieldFixedMatricesR3
open SpecialLinearPrimeKernelCompositeR8 CorrectedAutomorphismNormR6
namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
local notation "ker" => StandardLinearKernelAlgebraicActionR8.kernel F n p
local notation "psiOf" => StandardRegularPrimeSchemeR8.Linear.morphism F L n p
local notation "J" => unitEmbedding (algebraMap F L)

theorem coefficient_power_kernel (Y : GeneralLinearGroup (Fin n) F)
    (k m : ℕ) (z : ker) (b : Bool)
    (hb : z.val.right.1=(Multiplicative.ofAdd (1:ZMod 2))^(if b then 1 else 0)) :
    ((End.of (psiOf Y false k))^m) ≫
      (StandardKernelSchemeActionR8.Linear.action F L n p z).hom=
    psiOf (z.val*(StandardLinearRegularWordR8.word F n p Y 0 k)^m).left b (k*m) := by
  let T := (StandardLinearRegularWordR8.word F n p Y 0 k)^m
  have he : J (z.val*T).left=J z.val.left*matrixGraphHom L (Fin n) z.val.right.1
      (orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
        (iterateFrobeniusEquiv L p k) false) (J Y) m) := by
    change J (z.val.left*StandardLinearRegularActionR8.productAction F (Fin n) p z.val.right T.left)=_
    rw [map_mul]
    have hs := StandardLinearKernelAlgebraicActionR8.preferred_square F L n p z T.left
    rw [←StandardKernelSchemeActionR8.Linear.preferred_eq] at hs
    rw [hs]
    have hp := StandardRegularNormEmbeddingR8.Linear.left_power F L n p Y false k m
    change J T.left=orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p k) false) (J Y) m at hp
    change J z.val.left*matrixGraphHom L (Fin n) z.val.right.1 (J T.left)=_
    rw [hp]
  rw [StandardKernelSchemeActionR8.Linear.action_element]
  change ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k false 1 (J Y)))^m) ≫
    (innerHom L (Fin n) (J z.val.left)*graphHom L (Fin n) z.val.right.1).hom=
      SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p (k*m) b 1 (J (z.val*T).left)
  rw [kernel_after_power]
  change _=SpecialLinearPolynomialSchemeR8.word L (Fin n) p (k*m) b 1 ≫ (innerHom L (Fin n) (J (z.val*T).left)).hom
  rw [he]
  have hw : SpecialLinearPolynomialSchemeR8.power L (Fin n) p (k*m) ≫
      (graphHom L (Fin n) z.val.right.1).hom=
        SpecialLinearPolynomialSchemeR8.word L (Fin n) p (k*m) b 1 := by
    rw [hb,map_pow]
    exact power_graph_word L (Fin n) p (k*m) b
  rw [←Category.assoc,hw]
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [CharP L p]
  [Algebra (ZMod p) K] (e : K→ₐ[F]L) (f : ℕ) (hq : Nat.card F=p^f)
local notation "ker" => StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f
local notation "psiOf" => StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e
local notation "J" => (unitEmbedding e.toRingHom).comp (standardGU F K hquad n).subtype
local notation "sign" => StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq

theorem coefficient_power_kernel (Y : standardGU F K hquad n)
    (k m : ℕ) (z : ker) (b : Bool)
    (hb : sign z=(Multiplicative.ofAdd (1:ZMod 2))^(if b then 1 else 0)) :
    ((End.of (psiOf Y false k))^m) ≫
      (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom z).hom=
    psiOf (z.val*(StandardUnitaryRegularWordR8.word F K hquad n p Y f 0 k)^m).left b (k*m) := by
  let T := (StandardUnitaryRegularWordR8.word F K hquad n p Y f 0 k)^m
  have he : J (z.val*T).left=J z.val.left*matrixGraphHom L (Fin n) (sign z)
      (orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
        (iterateFrobeniusEquiv L p k) false) (J Y) m) := by
    change J (z.val.left*StandardUnitaryRegularActionR8.regularAction F K hquad n p z.val.right T.left)=_
    rw [map_mul]
    have hs := StandardUnitaryKernelAlgebraicActionR8.preferred_square F K L hquad n p f hq e.toRingHom z T.left
    rw [←StandardKernelSchemeActionR8.Unitary.preferred_eq] at hs
    change J (StandardUnitaryRegularActionR8.regularAction F K hquad n p z.val.right T.left)=
      matrixGraphHom L (Fin n) (sign z) (J T.left) at hs
    rw [hs]
    change J z.val.left*matrixGraphHom L (Fin n) (sign z)
      (unitEmbedding e.toRingHom ((StandardUnitaryRegularWordR8.word F K hquad n p Y f 0 k)^m).left.val)=_
    have hp := StandardRegularNormEmbeddingR8.Unitary.left_power F K L hquad n p e f hq Y false k m
    change J T.left=orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
      (iterateFrobeniusEquiv L p k) false) (J Y) m at hp
    change J z.val.left*matrixGraphHom L (Fin n) (sign z) (J T.left)=_
    rw [hp]
  rw [StandardKernelSchemeActionR8.Unitary.action_element]
  change ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k false 1 (J Y)))^m) ≫
    (innerHom L (Fin n) (J z.val.left)*graphHom L (Fin n) (sign z)).hom=
      SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p (k*m) b 1 (J (z.val*T).left)
  rw [kernel_after_power]
  change _=SpecialLinearPolynomialSchemeR8.word L (Fin n) p (k*m) b 1 ≫ (innerHom L (Fin n) (J (z.val*T).left)).hom
  rw [he]
  have hw : SpecialLinearPolynomialSchemeR8.power L (Fin n) p (k*m) ≫
      (graphHom L (Fin n) (sign z)).hom=
        SpecialLinearPolynomialSchemeR8.word L (Fin n) p (k*m) b 1 := by
    rw [hb,map_pow]
    exact power_graph_word L (Fin n) p (k*m) b
  rw [←Category.assoc,hw]
end Unitary
end Feit.StandardRegularMixedSchemeR8
