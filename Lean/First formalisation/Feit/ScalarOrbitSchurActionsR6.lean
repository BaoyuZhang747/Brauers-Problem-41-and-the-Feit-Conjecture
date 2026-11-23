import Feit.ScalarOrbitSchurLabelsR6
import Feit.MultialphabetPermutationR6
import Feit.SourceScalarLabelActionR5

/-! The genuine scalar permutation of full orbit Schur indices induces
the actual same-psi scalar label action and hence the determinant action
on dual labels. This is an index/action comparison, not a coefficient or
Harish-Chandra character conclusion. -/

noncomputable section
open scoped Classical
namespace Feit.ScalarOrbitSchurActionsR6
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open SourceScalarLabelActionR5 ScalarOrbitSchurLabelsR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀ x, phi x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d) [Finite (fixedTorus phi d)]
  (n N : ℕ)

local instance orbitFintype : Fintype (Orbits (torusAutomorphism phi d).toEquiv) :=
  Fintype.ofFinite _

theorem ofIndex_scalar (c : fixedTorus phi 1)
    (i : MultialphabetSchurBasisR6.Index (orbitDegree (torusAutomorphism phi d).toEquiv) n N) :
    ofIndex (torusAutomorphism phi d).toEquiv n N
      (MultialphabetPermutationR6.indexMap (orbitDegree (torusAutomorphism phi d).toEquiv) n N
        (scalarOrbitPermutation F L p psi phi Q hphi hQ d hd c)
        (scalarOrbitAction_degree F L p psi phi Q hphi hQ d hd c) i) =
    scalarLabelAction F L p psi phi Q hphi hQ d hd N c
      (ofIndex (torusAutomorphism phi d).toEquiv n N i) := by
  apply Subtype.ext
  funext o
  obtain ⟨x, rfl⟩ := (boundedScalarPermutation F L p psi phi Q hphi hQ d hd N c).surjective o
  rw [scalarLabelAction_apply, ofIndex_apply, ofIndex_apply]
  have he := MultialphabetPermutationR6.indexMap_labels
    (orbitDegree (torusAutomorphism phi d).toEquiv) n N
    (scalarOrbitPermutation F L p psi phi Q hphi hQ d hd c)
    (scalarOrbitAction_degree F L p psi phi Q hphi hQ d hd c) i x.val
  exact congrArg YoungDiagram.transpose he

theorem dual_ofIndex_scalar (c : fixedTorus phi 1)
    (i : MultialphabetSchurBasisR6.Index (orbitDegree (torusAutomorphism phi d).toEquiv) n N) :
    labelsEquiv F L p psi phi Q hphi hQ d hd N
      (ofIndex (torusAutomorphism phi d).toEquiv n N
        (MultialphabetPermutationR6.indexMap (orbitDegree (torusAutomorphism phi d).toEquiv) n N
          (scalarOrbitPermutation F L p psi phi Q hphi hQ d hd c)
          (scalarOrbitAction_degree F L p psi phi Q hphi hQ d hd c) i)) =
    FiniteTorusDeterminantLabelsR5.labelsEquiv phi d ℂ N
      (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi Q hphi hQ 1 Nat.one_pos c)
      (labelsEquiv F L p psi phi Q hphi hQ d hd N
        (ofIndex (torusAutomorphism phi d).toEquiv n N i)) := by
  rw [ofIndex_scalar, labelsEquiv_scalar]

end Feit.ScalarOrbitSchurActionsR6
