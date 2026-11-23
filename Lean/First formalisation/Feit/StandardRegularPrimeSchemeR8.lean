import Feit.SpecialLinearCorrectedPrimeSchemeR8
import Feit.StandardLinearRegularMatrixR8
import Feit.StandardUnitaryRegularMatrixR8

/-! Genuine polynomial scheme maps realize the original finite regular
prime/graph words on the embedded SL and SU points. The full chosen left
matrix is retained. These statements do not identify finite field actions
with scheme automorphisms, nor assume a finite-point comparison square. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardRegularPrimeSchemeR8
open SpecialLinearAmbientSchemeR6 FiniteFieldFixedMatricesR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] (n p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "A" => CommAlgCat.of L L

def originalPoint (g : SpecialLinearGroup (Fin n) F) :
    (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X :=
  (ambientPointEquiv L (Fin n) A).symm (SpecialLinearGroup.map (algebraMap F L) g)

theorem originalPoint_toGL (g : SpecialLinearGroup (Fin n) F) :
    SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A (originalPoint F L n g))=
      unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g) := by
  exact (congrArg SpecialLinearGroup.toGL
    ((ambientPointEquiv L (Fin n) A).apply_symm_apply
      (SpecialLinearGroup.map (algebraMap F L) g))).trans
        (SpecialLinearConjugateCoordinatesR7.toGL_map (Fin n) F (algebraMap F L) g)

def morphism (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ) : G ⟶ G :=
  SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k b 1
    (unitEmbedding (algebraMap F L) Y)

theorem matrix_embedding (Y x : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ) :
    SpecialLinearCorrectedPrimeSchemeR8.matrixAction L (Fin n) p k b 1
      (unitEmbedding (algebraMap F L) Y) (unitEmbedding (algebraMap F L) x)=
        unitEmbedding (algebraMap F L) (StandardLinearRegularMatrixR8.regularGAction F n p
          (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k) x) := by
  have ha : WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L 1 b (iterateFrobeniusEquiv L p k)
      (unitEmbedding (algebraMap F L) x)=
        StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b
          (unitEmbedding (algebraMap F L) x) := by
    cases b <;> apply Units.ext <;> rfl
  have hw := MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) b
    (SourceOptionalWordActionR8.linearPrimeRing F p k) (iterateFrobeniusEquiv L p k)
    (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k) x
  change unitEmbedding (algebraMap F L) Y*WeightCentralizerFrobeniusPowerR6.ambient
    (Fin n) L 1 b (iterateFrobeniusEquiv L p k) (unitEmbedding (algebraMap F L) x)*
      (unitEmbedding (algebraMap F L) Y)⁻¹=_
  rw [ha,StandardLinearRegularMatrixR8.word_matrix,map_mul,map_mul,map_inv]
  exact congrArg (fun z=>unitEmbedding (algebraMap F L) Y*z*
    (unitEmbedding (algebraMap F L) Y)⁻¹) hw.symm

theorem finite_point (Y : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ)
    (g : SpecialLinearGroup (Fin n) F) :
    originalPoint F L n g ≫ (morphism F L n p Y b k).hom.hom=
      originalPoint F L n (StandardLinearRegularExtensionR8.action F n p
        (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k) g) := by
  apply (ambientPointEquiv L (Fin n) A).injective
  apply SpecialLinearGroup.toGL_injective
  unfold morphism
  rw [SpecialLinearCorrectedPrimeSchemeR8.base_point,originalPoint_toGL,originalPoint_toGL,
    matrix_embedding]
  have hs := RegularSemilinearExtensionR8.action_square SpecialLinearGroup.toGL
    (RegularGroupConjugationR7.Linear.action F n)
    (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n)
    (StandardLinearRegularActionR8.square F (Fin n) p)
    (StandardLinearRegularWordR8.word F n p Y (if b then 1 else 0) k) g
  exact congrArg (unitEmbedding (algebraMap F L)) hs.symm
end Linear

namespace Unitary
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [CharP L p]
  [Algebra (ZMod p) K] (e : K→ₐ[F]L)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "A" => CommAlgCat.of L L

def originalPoint (g : standardSU F K hquad n) :
    (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X :=
  (ambientPointEquiv L (Fin n) A).symm (SpecialLinearGroup.map e.toRingHom
    (⟨g.val.val,((mem_standardSU F K hquad n g.val).mp g.property).2⟩ : SpecialLinearGroup (Fin n) K))

theorem originalPoint_toGL (g : standardSU F K hquad n) :
    SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A (originalPoint F K L hquad n e g))=
      unitEmbedding e.toRingHom g.val := by
  let gK : SpecialLinearGroup (Fin n) K :=
    ⟨g.val.val,((mem_standardSU F K hquad n g.val).mp g.property).2⟩
  calc
    _ = SpecialLinearGroup.toGL (SpecialLinearGroup.map e.toRingHom gK) :=
      congrArg SpecialLinearGroup.toGL
        ((ambientPointEquiv L (Fin n) A).apply_symm_apply _)
    _ = _ := by
      rw [SpecialLinearConjugateCoordinatesR7.toGL_map]
      apply Units.ext
      rfl

def morphism (Y : standardGU F K hquad n) (b : Bool) (k : ℕ) : G ⟶ G :=
  SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k b 1
    (unitEmbedding e.toRingHom Y.val)

include e in
theorem matrix_embedding (f : ℕ) (hq : Nat.card F=p^f)
    (Y x : standardGU F K hquad n) (b : Bool) (k : ℕ) :
    SpecialLinearCorrectedPrimeSchemeR8.matrixAction L (Fin n) p k b 1
      (unitEmbedding e.toRingHom Y.val) (unitEmbedding e.toRingHom x.val)=
        unitEmbedding e.toRingHom (StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p
          (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) x).val := by
  have ha : WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L 1 b (iterateFrobeniusEquiv L p k)
      (unitEmbedding e.toRingHom x.val)=
        StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b
          (unitEmbedding e.toRingHom x.val) := by
    cases b <;> apply Units.ext <;> rfl
  have hw := UnitaryPrimeWordEmbeddingR7.word_embedding F K hquad p L e n k b x
  change unitEmbedding e.toRingHom Y.val*WeightCentralizerFrobeniusPowerR6.ambient
    (Fin n) L 1 b (iterateFrobeniusEquiv L p k) (unitEmbedding e.toRingHom x.val)*
      (unitEmbedding e.toRingHom Y.val)⁻¹=_
  rw [ha,StandardUnitaryRegularMatrixR8.word_matrix F K hquad n p f hq]
  change _=unitEmbedding e.toRingHom (Y.val*
    (StandardUnitaryMatrixActionsR7.groupAction F n K hquad
      (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) b x).val*Y.val⁻¹)
  rw [map_mul,map_mul,map_inv]
  exact congrArg (fun z=>unitEmbedding e.toRingHom Y.val*z*
    (unitEmbedding e.toRingHom Y.val)⁻¹) hw.symm

theorem finite_point (f : ℕ) (hq : Nat.card F=p^f)
    (Y : standardGU F K hquad n) (b : Bool) (k : ℕ) (g : standardSU F K hquad n) :
    originalPoint F K L hquad n e g ≫ (morphism F K L hquad n p e Y b k).hom.hom=
      originalPoint F K L hquad n e (StandardUnitaryRegularExtensionR8.action F K hquad n p
        (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) g) := by
  apply (ambientPointEquiv L (Fin n) A).injective
  apply SpecialLinearGroup.toGL_injective
  unfold morphism
  rw [SpecialLinearCorrectedPrimeSchemeR8.base_point,originalPoint_toGL,originalPoint_toGL]
  have hm := matrix_embedding F K L hquad n p e f hq Y (toGU F K hquad n g) b k
  change SpecialLinearCorrectedPrimeSchemeR8.matrixAction L (Fin n) p k b 1
    (unitEmbedding e.toRingHom Y.val) (unitEmbedding e.toRingHom g.val)=_ at hm
  refine hm.trans ?_
  have hs := RegularSemilinearExtensionR8.action_square (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
    (StandardUnitaryRegularActionR8.square F K hquad n p)
    (StandardUnitaryRegularWordR8.word F K hquad n p Y f (if b then 1 else 0) k) g
  exact congrArg (fun x : standardGU F K hquad n=>unitEmbedding e.toRingHom x.val) hs.symm
end Unitary
end Feit.StandardRegularPrimeSchemeR8
