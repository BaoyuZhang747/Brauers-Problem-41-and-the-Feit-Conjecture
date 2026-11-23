import Feit.E6PartitionNormalizationR43

/-! The actual E6 A5 partition selects its coefficient field and nonzero
normalizing scalar. The two special labels are counted as labels, not as two
necessarily nonrational characters: Q(sqrt(q)) may itself be Q. Existing
finite exponent/census proofs are reused without recomputation. -/
noncomputable section
namespace Feit.E6InvolutionCoefficientChoiceR44
open PartitionJordanStringsR3 E6InvolutionPartitionExponentsR43
open E6PartitionNormalizationR43 E6FullTwistNormalizationR43

def coefficientField (q : ℕ) (mu : PartitionOf 6) : IntermediateField ℚ ℂ := by
  classical
  exact if mu = diagramEquiv 5 then quadraticField q else ⊥

theorem field_special (q : ℕ) :
    coefficientField q (diagramEquiv 5) = quadraticField q := by
  simp [coefficientField]

theorem field_nonspecial (q : ℕ) (mu : PartitionOf 6) (hmu : mu ≠ diagramEquiv 5) :
    coefficientField q mu = ⊥ := by
  simp [coefficientField, hmu]

/-- The scalar exists in the prescribed field, not an unspecified extension. -/
theorem exists_scalar (q : ℕ) (hq : 0 < q) (mu : PartitionOf 6) :
    ∃ c : coefficientField q mu, c ≠ 0 ∧ c ^ 2 = (q : coefficientField q mu) ^ naturalExponent mu := by
  classical
  by_cases hmu : mu = diagramEquiv 5
  · subst mu
    rw [field_special]
    exact ⟨quadraticScalar q 7, quadraticScalar_ne_zero q 7 hq, quadratic_special_scalar q⟩
  · let c : coefficientField q mu :=
      algebraMap ℚ (coefficientField q mu) (rationalScalar q (naturalExponent mu / 2))
    refine ⟨c, ?_, ?_⟩
    · exact (map_ne_zero (algebraMap ℚ (coefficientField q mu))).2
        (rationalScalar_ne_zero q (naturalExponent mu / 2) hq)
    · have h := congrArg (algebraMap ℚ (coefficientField q mu))
        (rational_partition_scalar q mu hmu)
      simpa only [c, map_pow, map_natCast] using h

def chosenScalar (q : ℕ) (hq : 0 < q) (mu : PartitionOf 6) : coefficientField q mu :=
  Classical.choose (exists_scalar q hq mu)

theorem chosenScalar_ne_zero (q : ℕ) (hq : 0 < q) (mu : PartitionOf 6) :
    chosenScalar q hq mu ≠ 0 := (Classical.choose_spec (exists_scalar q hq mu)).1

theorem chosenScalar_square (q : ℕ) (hq : 0 < q) (mu : PartitionOf 6) :
    chosenScalar q hq mu ^ 2 = (q : coefficientField q mu) ^ naturalExponent mu :=
  (Classical.choose_spec (exists_scalar q hq mu)).2

theorem field_of_odd (q : ℕ) (mu : PartitionOf 6) (h : partitionExponent mu % 2 = 1) :
    coefficientField q mu = quadraticField q := by
  rw [(odd_exponent_iff mu).mp h, field_special]

theorem field_of_even (q : ℕ) (mu : PartitionOf 6) (h : partitionExponent mu % 2 = 0) :
    coefficientField q mu = ⊥ := by
  apply field_nonspecial
  intro hm
  have ho := (odd_exponent_iff mu).mpr hm
  omega

/-- Exact existing 22/2/20 census, now tied to the actual field selector. -/
theorem original_label_split (q : ℕ) :
    Fintype.card (PartitionOf 6 × Fin 2) = 22 ∧
    Fintype.card {x : PartitionOf 6 × Fin 2 // partitionExponent x.1 % 2 = 1} = 2 ∧
    Fintype.card {x : PartitionOf 6 × Fin 2 // partitionExponent x.1 % 2 = 0} = 20 ∧
    (∀ x : PartitionOf 6 × Fin 2, partitionExponent x.1 % 2 = 1 →
      coefficientField q x.1 = quadraticField q) ∧
    (∀ x : PartitionOf 6 × Fin 2, partitionExponent x.1 % 2 = 0 →
      coefficientField q x.1 = ⊥) :=
  ⟨label_card, odd_label_card, even_label_card,
    fun x h => field_of_odd q x.1 h, fun x h => field_of_even q x.1 h⟩

end Feit.E6InvolutionCoefficientChoiceR44
