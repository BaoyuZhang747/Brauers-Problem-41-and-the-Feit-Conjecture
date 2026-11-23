import Feit.B2ConstituentEnumerationR31

/-! The final character assembly for the original HC commutant. The native
matrix-range enumeration is reused for arbitrary genuine simple-factor labels.
The characters, their injection and actual occurrence are constructed from the
SAME full commutant. No target HC or rational-series exhaustion is an input.
The original normalized Hecke/full-End dictionary and GM series inclusion
remain separate precise source applications. The B2 dependency supplies already
checked enumeration/character APIs; no B2-specific result is applied here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalHCLabelsR50
open Representation StandardMatrixProductCornerR2
open RepresentationIdempotentCornerR2 MatrixProductRangeIrreducibilityR2
open MatrixProductConstituentEnumerationR2

variable {G V I : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation ℂ G V)
  (full : MatrixProduct (K := ℂ) n ≃ₐ[ℂ] IntertwiningMap rho rho)
  (coordinate : ∀ i, n i)

private theorem exists_character (i : I) :
    ∃ chi : Irr G, Nonempty (Representation.Equiv chi.realization.representation
      (rangeRepresentation rho (imageIdempotent n rho full i (coordinate i)))) := by
  let tau := rangeRepresentation rho (imageIdempotent n rho full i (coordinate i))
  letI : IsIrreducible tau := range_irreducible n rho full i (coordinate i)
  letI : FiniteDimensional ℂ (Range rho (imageIdempotent n rho full i (coordinate i))) :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible tau
  let chi := Irr.ofOrdinary (ordinaryRealization tau)
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  refine ⟨chi, nonempty_representationEquiv_of_character_eq_of_irreducible_left
    chi.realization.representation tau ?_⟩
  change chi.realization.character = tau.character
  exact chi.realization_character.trans (ordinaryRealization_character tau)

private theorem range_occurs (i : I) (chi : Irr G)
    (hc : Nonempty (Representation.Equiv chi.realization.representation
      (rangeRepresentation rho (imageIdempotent n rho full i (coordinate i))))) :
    ∃ u : IntertwiningMap chi.realization.representation rho, u ≠ 0 := by
  let e := hc.some
  let f := rangeInclusion n rho full i (coordinate i)
  refine ⟨f.comp e.toIntertwiningMap, ?_⟩
  intro hz
  apply rangeInclusion_ne_zero n rho full i (coordinate i)
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := e.surjective v
  exact DFunLike.congr_fun hz w

/-- Actual distinct irreducible characters of the same induced space, indexed
by its full simple-factor decomposition. The coverage is deduced by the
retained matrix-unit enumeration, not supplied by the HC source. -/
theorem exists_irr_labels :
    ∃ chars : I → Irr G, Function.Injective chars ∧
      (∀ i, Nonempty (Representation.Equiv (chars i).realization.representation
        (rangeRepresentation rho (imageIdempotent n rho full i (coordinate i))))) ∧
      (∀ chi : Irr G,
        (∃ u : IntertwiningMap chi.realization.representation rho, u ≠ 0) ↔
          ∃! i, chars i = chi) := by
  classical
  choose chars hchars using exists_character n rho full coordinate
  have hinj : Function.Injective chars := by
    intro i j hij
    by_contra hne
    have hi := hchars i
    rw [hij] at hi
    exact distinct_ranges_not_equivalent n rho full coordinate i j hne
      ⟨hi.some.symm.trans (hchars j).some⟩
  refine ⟨chars, hinj, hchars, ?_⟩
  intro chi
  constructor
  · rintro ⟨u, hu⟩
    letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
    obtain ⟨i, hi, _⟩ := existsUnique_equivalent_range
      n rho full coordinate chi.realization.representation u hu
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
    exact range_occurs n rho full coordinate i (chars i) (hchars i)

include n full coordinate in
/-- The same constructed labels occur in the literal HC-induced character.
Its precise original HC and rational-series interpretation is attached only
after this native occurrence statement. -/
theorem exists_occurring_labels [FiniteDimensional ℂ V] :
    ∃ chars : I → Irr G, Function.Injective chars ∧
      (∀ i, characterInnerProduct rho.character (chars i : G → ℂ) ≠ 0) ∧
      (∀ chi : Irr G, characterInnerProduct rho.character (chi : G → ℂ) ≠ 0 ↔
        ∃! i, chars i = chi) := by
  classical
  obtain ⟨chars, hinj, _, hcoverage⟩ := exists_irr_labels n rho full coordinate
  have hocc (chi : Irr G) :
      characterInnerProduct rho.character (chi : G → ℂ) ≠ 0 ↔
        ∃! i, chars i = chi := by
    rw [characterInnerProduct_comm]
    have h := characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      chi.realization.representation rho
    change (characterInnerProduct chi.realization.character rho.character ≠ 0 ↔ _) at h
    rw [Irr.realization_character] at h
    exact h.trans (hcoverage chi)
  refine ⟨chars, hinj, ?_, hocc⟩
  intro i
  exact (hocc (chars i)).mpr ⟨i, rfl, fun j hj => hinj hj⟩

set_option pp.maxSteps 20000 in
#check exists_irr_labels
set_option pp.maxSteps 20000 in
#check exists_occurring_labels
end Feit.E8InvertedOriginalHCLabelsR50
