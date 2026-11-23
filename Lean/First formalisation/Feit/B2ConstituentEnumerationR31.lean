import Feit.B2SimpleGeneratorSwapR30
import Feit.F4OriginalConstituentBlockR30

/-! The five actual complex constituents of the SAME scalar-extended rational
B2 commutant. The characters are constructed from the primitive ranges, and
coverage and distinctness use the existing matrix-unit decomposition. No
complex simple module is restricted to the rational field. -/
noncomputable section
open scoped TensorProduct
namespace Feit.B2ConstituentEnumerationR31
open Representation B2RationalSplitModelInputR30 B2SimpleGeneratorSwapR30
open RationalHeckeCornerR2 RepresentationIdempotentCornerR2
open MatrixProductRangeIrreducibilityR2 MatrixProductConstituentEnumerationR2

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] (rho : Representation ℂ G V)
  {Q : ℚ} (h : Input Q)
  (alpha : ℂ ⊗[ℚ] Hecke Q ≃ₐ[ℂ] IntertwiningMap rho rho)

def coordinate (i : Label) : Index i := by
  cases i <;> dsimp [Index, size] <;> exact 0

def decomposition := matrixDecomposition Index (split h) rho alpha

def blockRepresentation (i : Label) :=
  rangeRepresentation rho
    (imageIdempotent Index rho (decomposition rho h alpha) i (coordinate i))

theorem exists_character (i : Label) :
    ∃ chi : Irr G, Nonempty (Representation.Equiv chi.realization.representation
      (blockRepresentation rho h alpha i)) := by
  let tau := blockRepresentation rho h alpha i
  letI : IsIrreducible tau :=
    range_irreducible Index rho (decomposition rho h alpha) i (coordinate i)
  letI : FiniteDimensional ℂ
      (Range rho (imageIdempotent Index rho (decomposition rho h alpha)
        i (coordinate i))) :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible tau
  let chi := Irr.ofOrdinary (ordinaryRealization tau)
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  refine ⟨chi, nonempty_representationEquiv_of_character_eq_of_irreducible_left
    chi.realization.representation tau ?_⟩
  change chi.realization.character = tau.character
  exact chi.realization_character.trans (ordinaryRealization_character tau)

theorem range_occurs (i : Label) (chi : Irr G)
    (hc : Nonempty (Representation.Equiv chi.realization.representation
      (blockRepresentation rho h alpha i))) :
    ∃ u : IntertwiningMap chi.realization.representation rho, u ≠ 0 := by
  let e := hc.some
  let f := rangeInclusion Index rho (decomposition rho h alpha) i (coordinate i)
  refine ⟨f.comp e.toIntertwiningMap, ?_⟩
  intro hz
  apply rangeInclusion_ne_zero Index rho (decomposition rho h alpha) i (coordinate i)
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := e.surjective v
  exact DFunLike.congr_fun hz w

theorem exists_labels :
    ∃ chars : Label → Irr G, Function.Injective chars ∧
      (∀ i, Nonempty (Representation.Equiv (chars i).realization.representation
        (blockRepresentation rho h alpha i))) ∧
      (∀ chi : Irr G,
        (∃ u : IntertwiningMap chi.realization.representation rho, u ≠ 0) ↔
          ∃! i, chars i = chi) := by
  classical
  choose chars hchars using exists_character rho h alpha
  have hinj : Function.Injective chars := by
    intro i j hij
    by_contra hne
    have hi := hchars i
    rw [hij] at hi
    exact distinct_ranges_not_equivalent Index rho (decomposition rho h alpha)
      coordinate i j hne ⟨hi.some.symm.trans (hchars j).some⟩
  refine ⟨chars, hinj, hchars, ?_⟩
  intro chi
  constructor
  · rintro ⟨u, hu⟩
    letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
    obtain ⟨i, hi, _⟩ := existsUnique_equivalent_range
      Index rho (decomposition rho h alpha) coordinate chi.realization.representation u hu
    have hci : chars i = chi := by
      apply Irr.ext
      intro g
      have he := congrFun (Representation.char_iso
        ((hchars i).some.trans hi.some.symm)) g
      change (chars i).realization.character g = chi.realization.character g at he
      simpa only [Irr.realization_character] using he
    exact ⟨i, hci, fun j hj => hinj (hj.trans hci.symm)⟩
  · rintro ⟨i, hi, _⟩
    subst chi
    exact range_occurs rho h alpha i (chars i) (hchars i)

end Feit.B2ConstituentEnumerationR31
