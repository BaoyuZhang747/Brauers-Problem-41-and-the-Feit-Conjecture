import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Solvable

/-!
# General complement conjugacy: a transparent published input

Proposed exact source: I. M. Isaacs, *Finite Group Theory*, GSM 92 (2008),
Theorem 3.12, printed pages 82--83.  This declaration is only a proposition;
no inhabitant, axiom or manuscript-specific consequence is supplied.
-/

namespace Feit.ComplementConjugacyInputR3

/-- Conjugacy of actual complements to a normal Hall subgroup, under the
published solvability alternative.  The conjugator is an ambient group element;
moving it into the normal subgroup is a separate derived step. -/
def PublishedInput : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
    (Nat.card N).Coprime N.index →
    (IsSolvable N ∨ IsSolvable (G ⧸ N)) →
    ∀ H K : Subgroup G, N.IsComplement' H → N.IsComplement' K →
      ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

end Feit.ComplementConjugacyInputR3
