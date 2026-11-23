import Feit.ActualBlockCoveringR2
import Feit.OuterActions

/-!
# Actual conjugacy invariance of block covering

Inner group automorphisms act on the group algebra by conjugating with the
literal group basis units. Central block idempotents are therefore fixed.
The previous covering transport then gives conjugacy invariance of the set
of lower blocks covered by an actual upper block. This does not assert that
there is only one covered block or that the covered blocks form one orbit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.ActualBlockCoveringR2
open ModularBlocks

universe u
variable {K G : Type u} [Field K] [Group G]

/-- Inner basis transport is literal conjugation in the group algebra. -/
theorem groupAlgebra_inner (g : G) (x : MonoidAlgebra K G) :
    MonoidAlgebra.mapDomainRingEquiv K (MulAut.conj g) x =
      MonoidAlgebra.single g 1 * x * MonoidAlgebra.single g⁻¹ 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add, add_mul]
  | single a r => simp [MulAut.conj_apply]

/-- Actual block idempotents are fixed by every inner automorphism. -/
@[simp] theorem mapBlock_inner (g : G) (B : Block K G) :
    mapBlock (MulAut.conj g) B = B := by
  apply Subtype.ext
  change MonoidAlgebra.mapDomainRingEquiv K (MulAut.conj g) B.val = B.val
  rw [groupAlgebra_inner, ← (B.property.central.comm (MonoidAlgebra.single g 1)).eq]
  simp [mul_assoc, ← MonoidAlgebra.one_def]

/-- Covering is invariant under the literal ambient conjugation of a lower
block of a normal subgroup. No lower-block stability is assumed. -/
theorem covers_conjugate_iff (N : Subgroup G) [N.Normal]
    (g : G) (B : Block K G) (b : Block K N) :
    Covers N B (mapBlock (conjugationAction N g) b) ↔ Covers N B b := by
  apply covers_lower_mapBlock_iff N (MulAut.conj g) (conjugationAction N g)
    (fun _ => rfl) B b
  exact mapBlock_inner g B

/-- Thus all actual conjugates of a covered block are covered. -/
theorem covers_conjugate (N : Subgroup G) [N.Normal]
    (B : Block K G) (b : Block K N) (h : Covers N B b) (g : G) :
    Covers N B (mapBlock (conjugationAction N g) b) :=
  (covers_conjugate_iff N g B b).mpr h

/-- A unique covered block is ambient invariant, derived from actual
conjugacy transport. Existence and uniqueness remain explicit. -/
theorem unique_covered_invariant (N : Subgroup G) [N.Normal]
    (B : Block K G) (b : Block K N) (h : Covers N B b)
    (hunique : ∀ b' : Block K N, Covers N B b' → b' = b) (g : G) :
    mapBlock (conjugationAction N g) b = b :=
  hunique _ (covers_conjugate N B b h g)

end Feit.ActualBlockCoveringR2
