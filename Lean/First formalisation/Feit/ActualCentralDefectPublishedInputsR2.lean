import Feit.ActualBlockCoveringConjugacyR2
import Feit.ActualBrauerProjectionR2

/-!
# General published central-defect factorization input

Navarro--Spaeth (2014), Hypothesis 5.1 and the paragraph following it,
printed page 725 (PDF page 31), give the general factorization and
intersection below. The reference and exact scope are recorded in
`central-defect-navarro-spath-resume2-reference-review.json`.

The coefficient-field scope is conservatively restricted to an algebraically
closed field of characteristic p. Blocks, covering and defect groups have
the actual group-algebra semantics already defined in the imported modules.
This file defines a universal proposition only. It supplies no axiom,
instance, proof or asserted inhabitant of that proposition, and uses it in
no manuscript theorem. In particular it contains no designated ordinary
character, rationality, character matching or common coefficient return.
-/

noncomputable section

namespace Feit.ActualCentralDefectPublishedInputsR2
open ModularBlocks ActualBlockCoveringR2 ActualBrauerProjectionR2

universe u

/-- The literal hypotheses of the general central-defect situation. This
predicate contains only hypotheses, not the factorization/intersection
conclusions. The lower defect subgroup is the actual subgroup of N cut out
by the specified ambient central subgroup Z. -/
def Hypothesis51 (p : ℕ) {K E : Type u} [Field K] [CharP K p] [Fact p.Prime]
    [Group E] [Finite E] (N : Subgroup E) [N.Normal] (Z : Subgroup E)
    (b : Block K N) (B : Block K E) (D : Subgroup E) : Prop :=
  Z ≤ N ∧
  Z ≤ Subgroup.center E ∧
  IsPGroup p (E ⧸ N) ∧
  (∀ g : E, mapBlock (conjugationAction N g) b = b) ∧
  IsDefectGroupByProjection p b (Z.subgroupOf N) ∧
  Covers N B b ∧
  (∀ B' : Block K E, Covers N B' b → B' = B) ∧
  IsDefectGroupByProjection p B D

/-- Published general input: every actual finite-group configuration
satisfying Hypothesis 5.1 has the stated actual subgroup factorization and
intersection. There is deliberately no inhabitant of this proposition here. -/
def FactorizationInput (p : ℕ) (K : Type u) [Field K] [IsAlgClosed K]
    [CharP K p] [Fact p.Prime] : Prop :=
  ∀ (E : Type u) [Group E] [Finite E] (N : Subgroup E) [N.Normal]
    (Z : Subgroup E) (b : Block K N) (B : Block K E) (D : Subgroup E),
    Hypothesis51 p N Z b B D → N ⊔ D = ⊤ ∧ N ⊓ D = Z

end Feit.ActualCentralDefectPublishedInputsR2
