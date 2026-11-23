import Feit.StandardRegularPrimeSchemeR8
import Feit.StandardKernelSchemeActionR8
import Feit.SpecialLinearInnerGraphSchemePointsR8

/-! The genuine kernel scheme action restricts to the SAME original
finite SL/SU action. The comparison is proved by literal matrix embeddings;
no density or finite-point faithfulness is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardKernelSchemeFinitePointsR8
open SpecialLinearAmbientSchemeR6 SpecialLinearInnerGraphSchemeR8
open SpecialLinearInnerGraphSchemePointsR8 FiniteFieldFixedMatricesR3

theorem base_action (L I : Type) [CommRing L] [Fintype I] [DecidableEq I]
    (h : GeneralLinearGroup I L) (q : Multiplicative (ZMod 2))
    (x : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)).X) :
    SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L)
      (x ≫ (SpecialLinearInnerGraphSchemeR8.action L I
        (⟨h,q⟩ : SemidirectProduct _ _ (matrixGraphHom L I))).hom.hom.hom))=
      h*matrixGraphHom L I q
        (SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L) x))*h⁻¹ := by
  have hh := action_point_toGL L I h q (CommAlgCat.of L L) x
  have hb : GeneralLinearInnerSchemeR7.baseMatrix L I h (CommAlgCat.of L L)=h := by
    apply Units.ext
    ext i j
    rfl
  rw [hb] at hh
  by_cases hq : q=1 <;> simpa [matrixGraphHom,hq] using hh

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
local notation "A" => CommAlgCat.of L L
open StandardRegularPrimeSchemeR8.Linear

theorem finite_point (x : StandardLinearKernelAlgebraicActionR8.kernel F n p)
    (g : SpecialLinearGroup (Fin n) F) :
    originalPoint F L n g ≫ (StandardKernelSchemeActionR8.Linear.action F L n p x).hom.hom.hom=
      originalPoint F L n (StandardLinearRegularExtensionR8.action F n p x.val g) := by
  apply (ambientPointEquiv L (Fin n) A).injective
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A
    (originalPoint F L n g ≫ (SpecialLinearInnerGraphSchemeR8.action L (Fin n)
      (⟨unitEmbedding (algebraMap F L) x.val.left,x.val.right.1⟩ : SemidirectProduct _ _ (matrixGraphHom L (Fin n)))).hom.hom.hom))=_
  rw [base_action,originalPoint_toGL,originalPoint_toGL]
  have hp := StandardKernelSchemeActionR8.Linear.preferred_eq F L n p x
  change matrixGraphHom L (Fin n) x.val.right.1=StandardLinearKernelAlgebraicActionR8.preferredAction F L n p x at hp
  rw [hp]
  change StandardLinearKernelAlgebraicActionR8.action F L n p x
    (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g))=_
  rw [StandardLinearKernelAlgebraicActionR8.inclusion_square]
  have hs := RegularSemilinearExtensionR8.action_square SpecialLinearGroup.toGL
    (RegularGroupConjugationR7.Linear.action F n)
    (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n)
    (StandardLinearRegularActionR8.square F (Fin n) p) x.val g
  exact congrArg (unitEmbedding (algebraMap F L)) hs.symm
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardRegularPrimeSchemeR8.Unitary
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [CharP L p]
  [Algebra (ZMod p) K] (e : K→ₐ[F]L) (f : ℕ) (hq : Nat.card F=p^f)
local notation "A" => CommAlgCat.of L L

theorem finite_point (x : StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f)
    (g : standardSU F K hquad n) :
    originalPoint F K L hquad n e g ≫
      (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom x).hom.hom.hom=
    originalPoint F K L hquad n e (StandardUnitaryRegularExtensionR8.action F K hquad n p x.val g) := by
  apply (ambientPointEquiv L (Fin n) A).injective
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A
    (originalPoint F K L hquad n e g ≫ (SpecialLinearInnerGraphSchemeR8.action L (Fin n)
      (⟨unitEmbedding e.toRingHom x.val.left.val,StandardKernelSchemeActionR8.Unitary.sign F K hquad n p f hq x⟩ : SemidirectProduct _ _ (matrixGraphHom L (Fin n)))).hom.hom.hom))=_
  rw [base_action,originalPoint_toGL,originalPoint_toGL]
  rw [StandardKernelSchemeActionR8.Unitary.preferred_eq]
  change StandardUnitaryKernelAlgebraicActionR8.action F K L hquad n p f hq e.toRingHom x
    (unitEmbedding e.toRingHom g.val)=_
  have hm := StandardUnitaryKernelAlgebraicActionR8.inclusion_square F K L hquad n p f hq e.toRingHom x (toGU F K hquad n g)
  change StandardUnitaryKernelAlgebraicActionR8.action F K L hquad n p f hq e.toRingHom x
    (unitEmbedding e.toRingHom g.val)=_ at hm
  refine hm.trans ?_
  have hs := RegularSemilinearExtensionR8.action_square (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
    (StandardUnitaryRegularActionR8.square F K hquad n p) x.val g
  exact congrArg (fun v : standardGU F K hquad n=>unitEmbedding e.toRingHom v.val) hs.symm
end Unitary
end Feit.StandardKernelSchemeFinitePointsR8
