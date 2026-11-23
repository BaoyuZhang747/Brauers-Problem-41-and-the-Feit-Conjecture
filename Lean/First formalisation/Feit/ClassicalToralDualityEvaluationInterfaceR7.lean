import Feit.ClassicalBlockRationalDLInterfaceR7

/-!
UNAPPROVED DEFINITION-ONLY DRAFT. No inhabitant or consumer.

Geck--Malle 2.4.4--5, 2.5.1(a), Lemma 2.5.7 (printed136--137,
152--156) give the fixed SAME-psi toral duality by the character-lattice
relation h*mu = lambda o F - lambda. In the actual SL/PGL coordinates,
X(SL)=Y(PGL)=Z^n/Z*1. Thus the relation is an integer-vector equality
modulo ONE common constant, not independent constants per block.

For the primal torus permutation v, F pulls an exponent a back to
Q*a(v i), Q=q or -q. The dual uses v.symm as in the registered core.
If the dual point is represented by diag(xi^a_i), with
psi(xi)=exp(2*pi*i/h), the corresponding character at diag(u_i) is
psi(product u_i^b_i) whenever Q*a(v i)-a_i=h*b_i+c.
The common c vanishes on determinant-one points. The literal primal
and dual conjugation formulas below transport these coordinates.

Permitted source interpretation is restricted to the actual algebraic
closure of finite F, prime characteristic p, SAME psi and the fixed
published U. This is universal in all concrete torus pairs and points;
it contains no source label, chi, beta or series-membership conclusion.
-/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ClassicalToralDualityEvaluationInterfaceR7
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)

/-- Signed exponent of the actual linear or unitary torus Frobenius. -/
def signedCard (graph : Bool) : ℤ :=
  if graph then -(Nat.card F : ℤ) else (Nat.card F : ℤ)

/-- The defining old toral-duality evaluation, on actual points and coordinates. -/
def ToralDualityEvaluationInput : Prop :=
  ∀ (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
    (h : ℕ) (xi : Lˣ) (a b : Fin D.n → ℤ) (c : ℤ)
    (u : Fin D.n → Lˣ)
    (s : dualTorusPoints F L D lower T) (t : torusPoints F L D lower T),
    0 < h → h.Coprime p →
    (psi xi).val = SignedComplexRootsR4.root (h : ℤ) →
    (∀ i, signedCard F D.graph * a (T.permutation i) - a i = (h : ℤ) * b i + c) →
    s.val.val = ProjGenLinGroup.mk
      (T.dualConjugator * diagonalUnit L (Fin D.n) (fun i => xi ^ a i) *
        T.dualConjugator⁻¹) →
    t.val.val = T.primalConjugator * diagonalUnit L (Fin D.n) u *
      T.primalConjugator⁻¹ →
    (∏ i, u i) = 1 →
    U.dualCharacter D lower T s t = (psi (∏ i, u i ^ b i)).val

end Feit.ClassicalToralDualityEvaluationInterfaceR7
