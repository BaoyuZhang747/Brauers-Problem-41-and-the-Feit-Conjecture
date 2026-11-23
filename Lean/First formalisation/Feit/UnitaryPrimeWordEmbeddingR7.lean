import Feit.StandardUnitaryMatrixActionsR7
import Feit.StandardUnitaryCyclicOuterR7
import Feit.MatrixPrimeFrobeniusR6

/-! Literal finite prime Frobenius powers on the original quadratic field
commute with the SAME e into L. This is an actual coefficient/graph matrix
square, independent of outer-quotient classification or a chosen extension. -/
noncomputable section
namespace Feit.UnitaryPrimeWordEmbeddingR7
open Matrix CenteredStandardUnitaryGroupR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 QuadraticFiniteFieldTraceOneR2
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def primeRing (k : ℕ) : K≃+*K := by
  let : Finite K := finite_extension F K hquad
  exact ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^k).toRingEquiv

theorem primeRing_apply (k : ℕ) (x : K) : primeRing F K hquad p k x=x^(p^k) := by
  let : Finite K := finite_extension F K hquad
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^k) x=_
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card]

variable (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  [CharP L p] (e : K→ₐ[F]L)

theorem primeRing_extension (k : ℕ) (x : K) :
    iterateFrobeniusEquiv L p k (e x)=e (primeRing F K hquad p k x) := by
  rw [primeRing_apply,iterateFrobeniusEquiv_def,map_pow]

theorem word_embedding (n k : ℕ) (b : Bool) (g : standardGU F K hquad n) :
    unitEmbedding e.toRingHom (groupAction F n K hquad (primeRing F K hquad p k) b g).val=
      matrixAction L (iterateFrobeniusEquiv L p k) b (unitEmbedding e.toRingHom g.val) :=
  embedding_action L F n K hquad e (iterateFrobeniusEquiv L p k) (primeRing F K hquad p k)
    (primeRing_extension F K hquad p L e k) b g

theorem scalar_stabilization (n k : ℕ) (b : Bool) (s t c : standardGU F K hquad n) (z : Lˣ)
    (hc : unitEmbedding e.toRingHom c.val=GeneralLinearGroup.scalar _ z)
    (hs : (MulAut.conj t*groupAction F n K hquad (primeRing F K hquad p k) b) s=c*s) :
    (MulAut.conj (unitEmbedding e.toRingHom t.val)*
      matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) b)
        (unitEmbedding e.toRingHom s.val)=
      GeneralLinearGroup.scalar _ z*unitEmbedding e.toRingHom s.val := by
  have he := congrArg (fun g : standardGU F K hquad n => unitEmbedding e.toRingHom g.val) hs
  change unitEmbedding e.toRingHom
    (t.val*(groupAction F n K hquad (primeRing F K hquad p k) b s).val*t.val⁻¹)=
      unitEmbedding e.toRingHom (c.val*s.val) at he
  rw [map_mul,map_mul,map_inv,word_embedding,map_mul,hc] at he
  exact he
end Feit.UnitaryPrimeWordEmbeddingR7
