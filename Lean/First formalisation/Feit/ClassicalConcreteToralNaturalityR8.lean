import Feit.ClassicalConcreteTorusPointsR8

/-! PROPOSED, UNAPPROVED definition-only old toral naturality.

Digne--Michel 11.3.10, under the actual two-Frobenius hypotheses of
11.3.8, specialized to the literal SL conjugation by C. The connected
central kernel is trivial and the image is the whole ambient group.
The transported primal torus is exactly C*T*C^-1; its character is
pulled back by the actual torusMap. The all-algebra scheme isomorphism
and Frobenius square are separately constructed, not arbitrary finite
maps. The previously registered type-A parabolic independence identifies
the transported parabolic with the fixed published-column convention.

Only upper toral columns are compared. No dual-character equality,
parameter conjugacy, rational-series membership, Green formula or
manuscript conclusion is included. One fixed published U and psi are
retained. No inhabitant or consumer is supplied.
-/
noncomputable section
namespace Feit.ClassicalConcreteToralNaturalityR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell]
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (U : PublishedSource F L ell psi)

/-- OLD universal pullback of actual toral columns along the literal
two-Frobenius algebraic conjugation. The three source-domain guards are
explicitly retained inside the proposition. -/
def ToralColumnNaturalityInput : Prop :=
  ∀ (_hclosed : IsAlgClosed L) (_hprime : ell.Prime) (_hchar : CharP L ell)
    (D : BlockDatum F L) (v : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
    (hw : ∀ i j, w (v i) = w (v j) ↔ w i = w j)
    (re rv : Equiv.Perm (Fin D.n))
    (he : re * D.permutation * re⁻¹ = D.permutation⁻¹)
    (hv : rv * v * rv⁻¹ = v⁻¹)
    (C : GeneralLinearGroup (Fin D.n) L)
    (hC : permutationUnit L D.permutation *
        matrixAction L (qFrobeniusEquiv F L) D.graph C =
      C * permutationUnit L v),
    let Ds := ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive v D.graph w hw
    ∀ (T : TorusPair F L Ds false)
      (theta : torusPoints F L D false
        (ClassicalConcreteTorusTransportR8.transportTorus F L D v w hw re rv he hv C hC T)
        →* ℂˣ)
      (g : rationalGroup F L Ds false),
      U.toralColumn D false
          (ClassicalConcreteTorusTransportR8.transportTorus F L D v w hw re rv he hv C hC T)
          theta (ClassicalConcreteTorusPointsR8.primalMap F L D v w hw C hC g) =
        U.toralColumn Ds false T
          (theta.comp (ClassicalConcreteTorusPointsR8.torusMap F L D v w hw re rv he hv C hC T)) g

end Feit.ClassicalConcreteToralNaturalityR8
