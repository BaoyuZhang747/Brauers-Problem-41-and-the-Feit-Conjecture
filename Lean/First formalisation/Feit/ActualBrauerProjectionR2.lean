import Feit.ModularBlockUnion
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.Preorder.Finite

/-! Actual coefficient projection onto a subgroup centralizer.

The projection is an explicit group-algebra element, obtained by deleting the
coefficients outside the centralizer. No multiplicativity on arbitrary elements
is asserted. The maximal-nonzero-projection predicate below is literal, with
genuine modular block idempotents. Its identification with published defect-group
terminology is separately source-reviewed; no covering-block theorem is assumed.
-/

noncomputable section
open scoped Classical

namespace Feit.ActualBrauerProjectionR2
open ModularBlocks

universe u
variable {K G : Type u} [Field K] [Group G]

def projection (D : Subgroup G) (x : MonoidAlgebra K G) : MonoidAlgebra K G :=
  MonoidAlgebra.ofCoeff (x.coeff.filter fun g => g ∈ Subgroup.centralizer (D : Set G))

@[simp] theorem projection_coeff (D : Subgroup G) (x : MonoidAlgebra K G) (g : G) :
    (projection D x).coeff g =
      if g ∈ Subgroup.centralizer (D : Set G) then x.coeff g else 0 := rfl

theorem projection_eq_zero_iff (D : Subgroup G) (x : MonoidAlgebra K G) :
    projection D x = 0 ↔ ∀ g ∈ Subgroup.centralizer (D : Set G), x.coeff g = 0 := by
  constructor
  · intro h g hg
    have := congrArg (fun z : MonoidAlgebra K G => z.coeff g) h
    simpa [hg] using this
  · intro h
    apply MonoidAlgebra.ext
    ext g
    by_cases hg : g ∈ Subgroup.centralizer (D : Set G) <;> simp [hg, h]

theorem projection_ne_zero_iff (D : Subgroup G) (x : MonoidAlgebra K G) :
    projection D x ≠ 0 ↔ ∃ g ∈ Subgroup.centralizer (D : Set G), x.coeff g ≠ 0 := by
  rw [ne_eq, projection_eq_zero_iff]
  push Not
  rfl

@[simp] theorem projection_bot (x : MonoidAlgebra K G) : projection ⊥ x = x := by
  apply MonoidAlgebra.ext
  ext g
  have hg : g ∈ Subgroup.centralizer ((⊥ : Subgroup G) : Set G) := by
    intro h hh
    have hh' : h = 1 := hh
    simp [hh']
  simp only [projection_coeff, if_pos hg]

theorem centralizer_sup_of_central (D Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) :
    Subgroup.centralizer ((D ⊔ Z : Subgroup G) : Set G) =
      Subgroup.centralizer (D : Set G) := by
  apply le_antisymm (Subgroup.centralizer_le (fun g hg =>
    (show D ≤ D ⊔ Z from le_sup_left) hg))
  intro g hg
  have hD : D ≤ Subgroup.centralizer ({g} : Set G) := by
    intro d hd
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hg d hd)
  have hZ' : Z ≤ Subgroup.centralizer ({g} : Set G) :=
    hZ.trans (Subgroup.center_le_centralizer _)
  intro d hd
  exact Subgroup.mem_centralizer_singleton_iff.mp ((sup_le hD hZ') hd)

theorem projection_sup_of_central (D Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (x : MonoidAlgebra K G) : projection (D ⊔ Z) x = projection D x := by
  simp only [projection, centralizer_sup_of_central D Z hZ]

/-- A maximal actual p-subgroup with nonzero centralizer projection of the
given genuine block idempotent. The coefficient characteristic is explicit. -/
def IsDefectGroupByProjection (p : ℕ) [Fact p.Prime] [CharP K p]
    (b : Block K G) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ projection D b.val ≠ 0 ∧
    ∀ Q : Subgroup G, D ≤ Q → IsPGroup p Q → projection Q b.val ≠ 0 → Q ≤ D

theorem central_p_subgroup_le {p : ℕ} [Fact p.Prime] [CharP K p]
    (b : Block K G) (D Z : Subgroup G) (hD : IsDefectGroupByProjection p b D)
    (hZ : IsPGroup p Z) (hcentral : Z ≤ Subgroup.center G) : Z ≤ D := by
  have hp : IsPGroup p (D ⊔ Z : Subgroup G) :=
    hD.1.to_sup_of_normal_left' hZ (hcentral.trans (Subgroup.center_le_normalizer _))
  have hn : projection (D ⊔ Z) b.val ≠ 0 := by
    simpa only [projection_sup_of_central D Z hcentral] using hD.2.1
  exact le_sup_right.trans (hD.2.2 (D ⊔ Z) le_sup_left hp hn)

theorem exists_defect_group_by_projection [Finite G] (p : ℕ) [Fact p.Prime]
    [CharP K p] (b : Block K G) : ∃ D, IsDefectGroupByProjection p b D := by
  let P : Subgroup G → Prop := fun D => IsPGroup p D ∧ projection D b.val ≠ 0
  have hbot : P ⊥ := ⟨IsPGroup.of_bot, by simpa only [projection_bot] using b.property.ne_zero⟩
  obtain ⟨D, _, hD⟩ := Finite.exists_le_maximal hbot
  exact ⟨D, hD.1.1, hD.1.2, fun Q hDQ hQ hn => hD.2 ⟨hQ, hn⟩ hDQ⟩

end Feit.ActualBrauerProjectionR2
