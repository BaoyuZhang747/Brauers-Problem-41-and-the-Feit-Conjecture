import Feit.CyclicLeviPrescribedRepresentationR29
import Feit.CyclicLeviCharacterLineR28

/-! The precise finite-character interface for the original adjoint quotient.
Its external source interpretation fixes the actual algebraic Levi with connected
centre, its rational-point quotient and its unipotent cuspidal character. The
predicate below has no inhabitant and makes no assertion for arbitrary carriers.
It is independent of the chosen root, local place and all extension characters.

Geck--Malle 1.4.13 supplies rational-point surjectivity for the connected central
kernel; 2.3.15 gives the literal unipotent character inflation. Frobenius
equivariance is functoriality of the canonical central quotient. Preservation of
cuspidality is recorded separately as the Harish--Chandra compatibility
consequence. The local coefficient-value dictionary is a distinct attachment.
-/
noncomputable section
namespace Feit.OriginalAdjointQuotientInputR29

open CyclicLiftInflatedSourceR14 (lowerAction)

/-- Exact original maps and characters; applicability is an explicit cited input. -/
def Input {S H : Type*} [Group S] [Fintype S] [Group H]
    (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
    (pi : L →* H) (psi : MulAut H) (lambda : Irr L) (thetaH : Irr H) : Prop :=
  Function.Surjective pi ∧
    (∀ l : L, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = psi (pi l)) ∧
    (∀ l : L, thetaH (pi l) = lambda l)

end Feit.OriginalAdjointQuotientInputR29
