import Feit.InductionIrreducibility
import Feit.SchurScalar

/-!
# Central constituents force the normal inertia induction criterion

An actual nonzero intertwiner from a central-subgroup constituent forces the
literal scalar restriction. Normal-subgroup induction is then irreducible
under the constituent inertia hypothesis. Faithfulness and cyclicity are not
needed for this implication; centrality already forces the constituent linear.
-/

noncomputable section

namespace Feit

variable {G : Type*} [Group G] (H C : Subgroup G) (hCH : C ≤ H)
  (hcentral : ∀ c : C, Subgroup.inclusion hCH c ∈ Subgroup.center H)

include hcentral

/-- A subgroup embedded centrally in H is commutative. -/
theorem isMulCommutative_of_central_inclusion : IsMulCommutative C where
  is_comm := ⟨fun a b => by
    apply Subtype.ext
    exact congrArg (fun h : H => (h : G))
      ((Subgroup.mem_center_iff.mp (hcentral a) (Subgroup.inclusion hCH b)).symm)⟩

/-- A genuine constituent of the restriction to a central subgroup gives
the homogeneous scalar character formula; no restriction formula is assumed. -/
theorem character_restriction_eq_degree_mul_of_central_above
    (χ : OrdinaryIrreducibleCharacter H) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0) :
    ∀ c : C, χ.character (Subgroup.inclusion hCH c) = (χ.degree : ℂ) * ν.character c := by
  let : IsMulCommutative C := isMulCommutative_of_central_inclusion H C hCH hcentral
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible ν.representation := ν.irreducible
  have hdegree : ν.degree = 1 := by
    simpa [OrdinaryIrreducibleCharacter.degree] using
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ν.representation
  obtain ⟨f, hf⟩ := hAbove
  have hfinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  intro c
  obtain ⟨a, ha⟩ := scalar_linearMap_of_commutes χ.representation
    (χ.representation (Subgroup.inclusion hCH c)) (fun h => by
      change χ.representation (Subgroup.inclusion hCH c) * χ.representation h =
        χ.representation h * χ.representation (Subgroup.inclusion hCH c)
      rw [← map_mul, ← map_mul]
      exact congrArg χ.representation ((Subgroup.mem_center_iff.mp (hcentral c) h).symm))
  have hν : ν.representation c = a • (1 : Module.End ℂ (Fin ν.dimension → ℂ)) := by
    apply LinearMap.ext
    intro v
    apply hfinj
    change f (ν.representation c v) = f (a • v)
    rw [f.isIntertwining]
    change χ.representation (Subgroup.inclusion hCH c) (f v) = f (a • v)
    rw [ha]
    simp
  have hνchar : ν.character c = a := by
    change LinearMap.trace ℂ _ (ν.representation c) = a
    rw [hν]
    simpa [OrdinaryIrreducibleCharacter.degree] using
      congrArg (fun n : ℕ => a * (n : ℂ)) hdegree
  rw [hνchar]
  change LinearMap.trace ℂ _ (χ.representation (Subgroup.inclusion hCH c)) = _
  rw [ha]
  simp [mul_comm]

variable [Fintype G] [H.Normal] [C.Normal]

/-- Source-shaped central-constituent induction irreducibility, proved from
actual intertwiners and the literal inertia condition. -/
theorem finiteInducedRepresentation_irreducible_of_central_above
    (χ : OrdinaryIrreducibleCharacter H) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0)
    (hinertia : ∀ x : G,
      (∀ c : C, ν.character (NormalInductionCriterion.normalConjugation C x c) =
        ν.character c) → x ∈ H) :
    Representation.IsIrreducible (finiteInducedRepresentation H χ.representation) :=
  finiteInducedRepresentation_irreducible_of_scalar_inertia H χ C hCH ν.character
    (character_restriction_eq_degree_mul_of_central_above H C hCH hcentral χ ν hAbove)
    hinertia

/-- The actual ordinary induced character afforded by central inertia data. -/
def ordinaryInducedOfCentralAbove
    (χ : OrdinaryIrreducibleCharacter H) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0)
    (hinertia : ∀ x : G,
      (∀ c : C, ν.character (NormalInductionCriterion.normalConjugation C x c) =
        ν.character c) → x ∈ H) : OrdinaryIrreducibleCharacter G := by
  letI := finiteInducedRepresentation_irreducible_of_central_above
    H C hCH hcentral χ ν hAbove hinertia
  exact ordinaryRealization (finiteInducedRepresentation H χ.representation)

theorem ordinaryInducedOfCentralAbove_character
    (χ : OrdinaryIrreducibleCharacter H) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0)
    (hinertia : ∀ x : G,
      (∀ c : C, ν.character (NormalInductionCriterion.normalConjugation C x c) =
        ν.character c) → x ∈ H) :
    (ordinaryInducedOfCentralAbove H C hCH hcentral χ ν hAbove hinertia).character =
      inducedCharacterFunction H χ.character := by
  unfold ordinaryInducedOfCentralAbove
  rw [ordinaryRealization_character, finiteInducedRepresentation_character]
  rfl

/-- The same irreducibility endpoint with the extensional Irr.LiesAbove
relation from the character interface. -/
theorem finiteInducedRepresentation_irreducible_of_central_liesAbove
    (χ : OrdinaryIrreducibleCharacter H) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : Irr.LiesAbove (Subgroup.inclusion hCH) (Irr.ofOrdinary ν) (Irr.ofOrdinary χ))
    (hinertia : ∀ x : G,
      (∀ c : C, ν.character (NormalInductionCriterion.normalConjugation C x c) =
        ν.character c) → x ∈ H) :
    Representation.IsIrreducible (finiteInducedRepresentation H χ.representation) := by
  apply finiteInducedRepresentation_irreducible_of_central_above H C hCH hcentral χ ν
    _ hinertia
  exact (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations
    (Subgroup.inclusion hCH) (Irr.ofOrdinary ν) (Irr.ofOrdinary χ)
    ν.representation χ.representation rfl rfl).mp hAbove

end Feit
