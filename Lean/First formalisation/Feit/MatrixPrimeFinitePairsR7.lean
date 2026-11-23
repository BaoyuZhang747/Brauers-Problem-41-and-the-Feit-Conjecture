import Feit.StandardLinearAutomorphismsR3
import Feit.EmbeddedAutomorphismPairsR7
import Feit.FinitePrimeWordEmbeddingR7
import Feit.UnitaryPrimeWordEmbeddingR7

/-! The actual algebraic prime coefficient, graph and Frobenius maps paired
with their ORIGINAL finite SL/SU actions through the SAME embedding. Frobenius
has finite action identity but remains a nontrivial algebraic coordinate. -/
noncomputable section
open scoped Classical
namespace Feit.MatrixPrimeFinitePairsR7
open Matrix MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6
open FiniteFieldFixedMatricesR3 EmbeddedAutomorphismPairsR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

def embedding : SpecialLinearGroup (Fin n) F→*GeneralLinearGroup (Fin n) L :=
  (unitEmbedding (algebraMap F L)).comp SpecialLinearGroup.toGL

theorem embedding_injective : Function.Injective (embedding F L n) := by
  intro a b hab
  apply (StandardLinearFixedPointsR6.specialEquiv F L n).injective
  exact Subtype.ext hab

def graph : pairs (embedding F L n) :=
  ⟨(MatrixGraphFrobeniusR3.inverseTranspose,StandardLinearAutomorphismsR3.graph F (Fin n)),by
    intro x
    change unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (StandardLinearAutomorphismsR3.graph F (Fin n) x))=_
    rw [StandardLinearAutomorphismsR3.toGL_graph]
    apply Units.ext
    rfl⟩

def frobenius : pairs (embedding F L n) :=
  ⟨(FiniteClassicalLangStatementR6.linearFrobenius F L n,1),by
    intro x
    exact (StandardLinearFixedPointsR6.specialEquiv F L n x).property.1.symm⟩

variable (p : ℕ) [Fact p.Prime] [CharP L p]

def coefficient (k : ℕ) : pairs (embedding F L n) :=
  ⟨(coefficientFrobenius (Fin n) L p k,
    LinearCoefficientAutomorphismsR3.specialLinear (FinitePrimeWordEmbeddingR7.primeField F L p k)),by
    intro x
    apply Units.ext
    ext i j
    change algebraMap F L (FinitePrimeWordEmbeddingR7.primeField F L p k ((x:Matrix (Fin n) (Fin n) F) i j))=
      iterateFrobeniusEquiv L p k (algebraMap F L ((x:Matrix (Fin n) (Fin n) F) i j))
    exact (FinitePrimeWordEmbeddingR7.primeField_extension F L p k _).symm⟩

theorem coefficient_algebraic (k : ℕ) : algebraic (embedding F L n) (coefficient F L n p k)=coefficientFrobenius (Fin n) L p k := rfl

theorem coefficient_finite (k : ℕ) : finiteAction (embedding F L n) (coefficient F L n p k)=
    LinearCoefficientAutomorphismsR3.specialLinear (FinitePrimeWordEmbeddingR7.primeField F L p k) := rfl

theorem graph_finite : finiteAction (embedding F L n) (graph F L n)=StandardLinearAutomorphismsR3.graph F (Fin n) := rfl

theorem frobenius_finite : finiteAction (embedding F L n) (frobenius F L n)=1 := rfl
end Linear

namespace Unitary
variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L) (n : ℕ)

def embedding : standardSU F K hquad n→*GeneralLinearGroup (Fin n) L :=
  (unitEmbedding e.toRingHom).comp (standardSU F K hquad n).subtype

theorem embedding_injective : Function.Injective (embedding F K L hquad e n) := by
  intro a b hab
  apply (StandardUnitaryFixedPointsR6.specialEquiv F L n K hquad e).injective
  exact Subtype.ext hab

def graph : pairs (embedding F K L hquad e n) :=
  ⟨(MatrixGraphFrobeniusR3.inverseTranspose,StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n),by
    intro x
    change unitEmbedding e.toRingHom (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n x).val=_
    rw [StandardSpecialUnitaryAutomorphismsR3.graph_val]
    apply Units.ext
    rfl⟩

def frobenius : pairs (embedding F K L hquad e n) :=
  ⟨(StandardUnitaryFixedPointsR6.standardF F L n,1),by
    intro x
    exact (StandardUnitaryFixedPointsR6.specialEquiv F L n K hquad e x).property.1.symm⟩

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [CharP L p]

def coefficient (k : ℕ) : pairs (embedding F K L hquad e n) :=
  ⟨(coefficientFrobenius (Fin n) L p k,
    StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)),by
    intro x
    apply Units.ext
    ext i j
    change e (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k (x.val.val i j))=
      iterateFrobeniusEquiv L p k (e (x.val.val i j))
    exact (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k _).symm⟩

theorem coefficient_algebraic (k : ℕ) : algebraic (embedding F K L hquad e n) (coefficient F K L hquad e n p k)=coefficientFrobenius (Fin n) L p k := rfl

theorem coefficient_finite (k : ℕ) : finiteAction (embedding F K L hquad e n) (coefficient F K L hquad e n p k)=
    StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) := rfl

theorem graph_finite : finiteAction (embedding F K L hquad e n) (graph F K L hquad e n)=StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n := rfl

theorem frobenius_finite : finiteAction (embedding F K L hquad e n) (frobenius F K L hquad e n)=1 := rfl
end Unitary
end Feit.MatrixPrimeFinitePairsR7
