import Feit.SourceScalarDomainPairingR6
import Feit.FiniteTorusDomainLabelsR6

/-! The literal source scalar-label action for domain automorphisms. Scalar
support moves by the inverse scalar automorphism, because Irr automorphisms
are inverse pullback. The comparison with the dual label uses the same psi
and the proved cyclic pairing, not a prescribed label correspondence. -/

noncomputable section
open scoped BigOperators
namespace Feit.SourceScalarDomainLabelsR6
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open SourceScalarDualOrbitsR5 SourceScalarDeterminantBridgeR5
open FiniteTorusDomainActionR6 SourceScalarDomainPairingR6

variable {L : Type*} [Field L] (φ a : MulAut Lˣ) (hc : Commute φ a) (d : ℕ)

theorem torus_inverse_commute :
    Commute (torusAutomorphism φ d) (torusEquiv φ a hc d).symm := by
  apply MulEquiv.ext
  intro x
  exact (torusEquiv_symm_frobenius φ a hc d x).symm

def boundedScalarEquiv (n : ℕ) : Equiv.Perm (BoundedOrbits (torusAutomorphism φ d).toEquiv n) :=
  scalarEquiv (torusAutomorphism φ d) (torusEquiv φ a hc d).symm
    (torus_inverse_commute φ a hc d) n

theorem boundedScalarEquiv_degree (n : ℕ)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    degree (torusAutomorphism φ d).toEquiv (boundedScalarEquiv φ a hc d n o) =
      degree (torusAutomorphism φ d).toEquiv o :=
  scalarEquiv_degree _ _ _ _ o

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0) (hd : 0 < d)

theorem boundedOrbitEquiv_domain (n : ℕ)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n (boundedScalarEquiv φ a hc d n o) =
      dualEquiv φ a hc ℂ d n (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n o) := by
  apply Subtype.ext
  rcases o with ⟨o,ho⟩
  induction o using Quotient.inductionOn with
  | h s =>
    change Quotient.mk _ (dualCharacter F L p ψ φ Q hφ hQ d hd
      ((torusEquiv φ a hc d).symm s)) =
      Quotient.mk _ (characterEquiv φ a hc ℂ d (dualCharacter F L p ψ φ Q hφ hQ d hd s))
    rw [dualCharacter_domain]

section Labels
variable [Finite (fixedTorus φ d)]
local instance scalarBounded_finite (n : ℕ) :
    Finite (BoundedOrbits (torusAutomorphism φ d).toEquiv n) := by
  have : Finite (Orbits (torusAutomorphism φ d).toEquiv) := inferInstance
  exact Finite.of_injective Subtype.val Subtype.val_injective
local instance scalarBounded_fintype (n : ℕ) :
    Fintype (BoundedOrbits (torusAutomorphism φ d).toEquiv n) := Fintype.ofFinite _

omit F p ψ Q hφ hQ hd in
def scalarLabelDomain (n : ℕ) (lam : ScalarLabels L φ d n) : ScalarLabels L φ d n := by
  classical
  let E := boundedScalarEquiv φ a hc d n
  refine ⟨fun o => lam.val (E.symm o), ?_⟩
  rw [← Equiv.sum_comp E (fun o => degree (torusAutomorphism φ d).toEquiv o *
    (lam.val (E.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, degree (torusAutomorphism φ d).toEquiv (E o) * (lam.val o).card =
        ∑ o, degree (torusAutomorphism φ d).toEquiv o * (lam.val o).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedScalarEquiv_degree]
    _ = n := lam.property

omit F p ψ Q hφ hQ hd in
theorem scalarLabelDomain_apply (n : ℕ) (lam : ScalarLabels L φ d n)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    (scalarLabelDomain φ a hc d n lam).val (boundedScalarEquiv φ a hc d n o) = lam.val o :=
  congrArg lam.val ((boundedScalarEquiv φ a hc d n).symm_apply_apply o)

theorem labelsEquiv_domain (n : ℕ) (lam : ScalarLabels L φ d n) :
    labelsEquiv F L p ψ φ Q hφ hQ d hd n (scalarLabelDomain φ a hc d n lam) =
      FiniteTorusDomainLabelsR6.labelsEquiv φ a hc d n
        (labelsEquiv F L p ψ φ Q hφ hQ d hd n lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨o,rfl⟩ := ((boundedScalarEquiv φ a hc d n).trans
    (boundedOrbitEquiv F L p ψ φ Q hφ hQ d hd n)).surjective o
  simp only [Equiv.trans_apply]
  rw [labelsEquiv_apply, scalarLabelDomain_apply, boundedOrbitEquiv_domain,
    FiniteTorusDomainLabelsR6.labelsEquiv_apply, labelsEquiv_apply]

end Labels
end Feit.SourceScalarDomainLabelsR6
