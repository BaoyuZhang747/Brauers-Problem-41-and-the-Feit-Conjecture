import Feit.StandardSpecialSchemeFixedPointsR8
import Feit.StandardKernelSchemeFinitePointsR8

/-! The literal embedding of the original finite SL/SU into base-scheme
points, with exact fixed-point range and the actual kernel/generator action
squares. These are the original finite coordinates for the skew product. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardSpecialSchemeCoordinatesR8
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open StandardSpecialSchemeFixedPointsR8 SpecialLinearAmbientSchemeR6

theorem matrixHom_pointEquiv (L I : Type) [Field L] [Fintype I] [DecidableEq I]
    (x : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)).X) :
    matrixHom L I (AlgebraicSchemeBasePointsR8.pointEquiv L _ x)=
      SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L) x) := by
  change SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L)
    ((AlgebraicSchemeBasePointsR8.pointEquiv L _).symm
      ((AlgebraicSchemeBasePointsR8.pointEquiv L _) x)))=_
  rw [MulEquiv.symm_apply_apply]

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n p f : ℕ) [Fact p.Prime] [CharP L p]
  (hq : Nat.card F=p^f)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "S" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1
local notation "ee" => StandardSpecialSchemeFixedPointsR8.Linear.originalEquiv F L n p f hq

def embedding : SpecialLinearGroup (Fin n) F →* (base L ⟶ (G).X) :=
  (fixedPoints L S).subtype.comp (ee).toMonoidHom

theorem embedding_injective : Function.Injective (embedding F L n p f hq) :=
  Subtype.val_injective.comp (ee).injective

theorem embedding_point (g : SpecialLinearGroup (Fin n) F) :
    embedding F L n p f hq g=AlgebraicSchemeBasePointsR8.pointEquiv L G
      (StandardRegularPrimeSchemeR8.Linear.originalPoint F L n g) := by
  apply matrixHom_injective L (Fin n)
  exact (StandardSpecialSchemeFixedPointsR8.Linear.originalEquiv_matrix F L n p f hq g).trans
    ((matrixHom_pointEquiv L (Fin n) _).trans
      (StandardRegularPrimeSchemeR8.Linear.originalPoint_toGL F L n g)).symm

theorem embedding_range : (embedding F L n p f hq).range=fixedPoints L S := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ((ee) g).property
  · intro hx
    refine ⟨(ee).symm ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val ((ee).apply_symm_apply ⟨x,hx⟩)

theorem embedding_fixed (g : SpecialLinearGroup (Fin n) F) :
    embedding F L n p f hq g ≫ (S).hom.hom=embedding F L n p f hq g :=
  ((ee) g).property

variable [Algebra (ZMod p) F]
theorem kernel_point (x : StandardLinearKernelAlgebraicActionR8.kernel F n p)
    (g : SpecialLinearGroup (Fin n) F) :
    embedding F L n p f hq g ≫ (StandardKernelSchemeActionR8.Linear.action F L n p x).hom.hom.hom=
      embedding F L n p f hq (StandardLinearRegularExtensionR8.action F n p x.val g) := by
  rw [embedding_point,embedding_point,←AlgebraicSchemeBasePointsR8.pointEquiv_natural]
  exact congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G)
    (StandardKernelSchemeFinitePointsR8.Linear.finite_point F L n p x g)

theorem prime_point (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ)
    (g : SpecialLinearGroup (Fin n) F) :
    embedding F L n p f hq g ≫ (StandardRegularPrimeSchemeR8.Linear.morphism F L n p Y b k).hom.hom=
      embedding F L n p f hq (StandardLinearRegularExtensionR8.action F n p
        (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k) g) := by
  rw [embedding_point,embedding_point,←AlgebraicSchemeBasePointsR8.pointEquiv_natural]
  exact congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G)
    (StandardRegularPrimeSchemeR8.Linear.finite_point F L n p Y b k g)
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L] [IsAlgClosed L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L) (n p f : ℕ)
  [Fact p.Prime] [CharP L p] (hq : Nat.card F=p^f)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "S" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1
local notation "ee" => StandardSpecialSchemeFixedPointsR8.Unitary.originalEquiv F K L hquad e n p f hq

def embedding : standardSU F K hquad n →* (base L ⟶ (G).X) :=
  (fixedPoints L S).subtype.comp (ee).toMonoidHom

theorem embedding_injective : Function.Injective (embedding F K L hquad e n p f hq) :=
  Subtype.val_injective.comp (ee).injective

theorem embedding_point (g : standardSU F K hquad n) :
    embedding F K L hquad e n p f hq g=AlgebraicSchemeBasePointsR8.pointEquiv L G
      (StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e g) := by
  apply matrixHom_injective L (Fin n)
  exact (StandardSpecialSchemeFixedPointsR8.Unitary.originalEquiv_matrix F K L hquad e n p f hq g).trans
    ((matrixHom_pointEquiv L (Fin n) _).trans
      (StandardRegularPrimeSchemeR8.Unitary.originalPoint_toGL F K L hquad n e g)).symm

theorem embedding_range : (embedding F K L hquad e n p f hq).range=fixedPoints L S := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ((ee) g).property
  · intro hx
    refine ⟨(ee).symm ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val ((ee).apply_symm_apply ⟨x,hx⟩)

theorem embedding_fixed (g : standardSU F K hquad n) :
    embedding F K L hquad e n p f hq g ≫ (S).hom.hom=embedding F K L hquad e n p f hq g :=
  ((ee) g).property

variable [Algebra (ZMod p) K]
theorem kernel_point (x : StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f)
    (g : standardSU F K hquad n) :
    embedding F K L hquad e n p f hq g ≫
      (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom x).hom.hom.hom=
      embedding F K L hquad e n p f hq (StandardUnitaryRegularExtensionR8.action F K hquad n p x.val g) := by
  rw [embedding_point,embedding_point,←AlgebraicSchemeBasePointsR8.pointEquiv_natural]
  exact congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G)
    (StandardKernelSchemeFinitePointsR8.Unitary.finite_point F K L hquad n p e f hq x g)

theorem prime_point (Y : standardGU F K hquad n) (b : Bool) (k : ℕ)
    (g : standardSU F K hquad n) :
    embedding F K L hquad e n p f hq g ≫
      (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e Y b k).hom.hom=
      embedding F K L hquad e n p f hq (StandardUnitaryRegularExtensionR8.action F K hquad n p
        (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) g) := by
  rw [embedding_point,embedding_point,←AlgebraicSchemeBasePointsR8.pointEquiv_natural]
  exact congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G)
    (StandardRegularPrimeSchemeR8.Unitary.finite_point F K L hquad n p e f hq Y b k g)
end Unitary
end Feit.StandardSpecialSchemeCoordinatesR8