import Feit.TypeA4RootCoordinatesR20
import Feit.TypeA4PairGlueFormR20

/-! The literal order-five quotient of the original glued lattice has exactly
the two original A4 root sets among its norm-two kernel vectors. No finite
torus character or finite-group centralizer identification is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairKernelRootsR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4LatticeRationalFormR20 TypeA4PairGlueLatticeR20
open TypeA4PairGlueFormR20 TypeA4RootCoordinatesR20

theorem cocharacter_pair_norm_two (a b : Cocharacter (Fin 5))
    (h : (∑ i, (a.val i) ^ 2) + (∑ i, (b.val i) ^ 2) = 2) :
    (∃ i j : Fin 5, i ≠ j ∧ a = coroot (Fin 5) i j ∧ b = 0) ∨
      (∃ i j : Fin 5, i ≠ j ∧ a = 0 ∧ b = coroot (Fin 5) i j) := by
  by_cases ha : a = 0
  · have hb : (∑ i, (b.val i) ^ 2) = 2 := by simpa [ha] using h
    obtain ⟨i, j, hij, hb⟩ := (cocharacter_norm_two_iff b).mp hb
    exact Or.inr ⟨i, j, hij, ha, hb⟩
  · have haval : a.val ≠ 0 := fun hz => ha (Subtype.ext hz)
    have hlow := two_le_sum_sq a.val a.property haval
    have hnonneg : 0 ≤ ∑ i, (b.val i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (b.val i)
    have hbq : (∑ i, (b.val i) ^ 2) = 0 := by omega
    have hb : b = 0 := Subtype.ext (sum_sq_eq_zero b.val hbq)
    have haq : (∑ i, (a.val i) ^ 2) = 2 := by omega
    obtain ⟨i, j, hij, ha⟩ := (cocharacter_norm_two_iff a).mp haq
    exact Or.inl ⟨i, j, hij, ha, hb⟩

theorem root_form (i j : Fin 5) (hij : i ≠ j) :
    form (root (Fin 5) i j) (root (Fin 5) i j) = 2 := by
  rw [← rootInclusion_coroot, form_rootInclusion]
  have h := coroot_sum_sq i j hij
  simp only [pow_two] at h
  exact_mod_cast h

theorem rootPair_norm_two_iff (x : WeightPair) :
    (x ∈ rootPair ∧ pairForm x x = 2) ↔
      (∃ i j : Fin 5, i ≠ j ∧ x = (root (Fin 5) i j, 0)) ∨
        (∃ i j : Fin 5, i ≠ j ∧ x = (0, root (Fin 5) i j)) := by
  constructor
  · rintro ⟨hx, hnorm⟩
    change x.1 ∈ rootInclusion.range ∧ x.2 ∈ rootInclusion.range at hx
    obtain ⟨a, ha⟩ := hx.1
    obtain ⟨b, hb⟩ := hx.2
    have hxeq : x = (rootInclusion a, rootInclusion b) :=
      Prod.ext ha.symm hb.symm
    subst x
    have hi : (∑ i, (a.val i) ^ 2) + (∑ i, (b.val i) ^ 2) = 2 := by
      simp only [pairForm, form_rootInclusion] at hnorm
      simp only [pow_two]
      exact_mod_cast hnorm
    rcases cocharacter_pair_norm_two a b hi with ⟨i, j, hij, rfl, rfl⟩ |
        ⟨i, j, hij, rfl, rfl⟩
    · exact Or.inl ⟨i, j, hij, by simp only [rootInclusion_coroot, map_zero]⟩
    · exact Or.inr ⟨i, j, hij, by simp only [rootInclusion_coroot, map_zero]⟩
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · refine ⟨?_, ?_⟩
      · exact ⟨⟨coroot (Fin 5) i j, rootInclusion_coroot i j⟩,
          rootInclusion.range.zero_mem⟩
      · simpa [pairForm] using root_form i j hij
    · refine ⟨?_, ?_⟩
      · exact ⟨rootInclusion.range.zero_mem,
          ⟨coroot (Fin 5) i j, rootInclusion_coroot i j⟩⟩
      · simpa [pairForm] using root_form i j hij

/-- The first discriminant coordinate is the actual order-five quotient. -/
def rootResidue : glued →+ ZMod 5 :=
  glueCoordinateEquiv.toAddMonoidHom.comp glueProjection

theorem rootResidue_apply (x : glued) :
    rootResidue x = discriminant x.val.1 := rfl

theorem rootResidue_surjective : Function.Surjective rootResidue :=
  glueCoordinateEquiv.surjective.comp glueProjection_surjective

theorem rootResidue_kernel :
    rootResidue.ker = rootPair.comap glued.subtype := by
  rw [rootPair_in_glued_eq_kernel]
  ext x
  change glueCoordinateEquiv (glueProjection x) = 0 ↔ glueProjection x = 0
  exact ⟨fun h => glueCoordinateEquiv.injective
      (h.trans (map_zero glueCoordinateEquiv).symm),
    fun h => by rw [h, map_zero]⟩

/-- The original root-pair kernel has exactly the two literal A4 root sets. -/
theorem kernel_norm_two_iff (x : glued) :
    (rootResidue x = 0 ∧ pairForm x.val x.val = 2) ↔
      (∃ i j : Fin 5, i ≠ j ∧ x.val = (root (Fin 5) i j, 0)) ∨
        (∃ i j : Fin 5, i ≠ j ∧ x.val = (0, root (Fin 5) i j)) := by
  change (x ∈ rootResidue.ker ∧ pairForm x.val x.val = 2) ↔ _
  rw [rootResidue_kernel]
  exact rootPair_norm_two_iff x.val

end Feit.TypeA4PairKernelRootsR20
