import Feit.NormalBaseCentralizer

/-!
# The same central constituent on the lower side

The upper central constituent forces its scalar restriction. Equality of
normalized restrictions on the common centralizer then forces the lower
scalar restriction, and positive character pairing gives an actual nonzero
lower constituent intertwiner. Thus the lower constituent is derived from
the preceding matched correspondence, not inserted as an extra assumption.
-/

noncomputable section

namespace Feit.NormalBase

open scoped BigOperators Classical
open NormalInductionCriterion

variable {A : Type*} [Group A] (V U Z N : Subgroup A)
  (hD : V ⊓ Subgroup.centralizer (N : Set A) ≤ U)
  (hZ : Z ≤ Subgroup.centralizer (N : Set A))

/-- The normalized matched restriction transfers the actual central
constituent's scalar character formula to the lower character. -/
theorem lower_scalar_of_normalized_restriction
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup A))
    (hcentral : ∀ c : (V ⊓ Z : Subgroup A),
      Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hnormalized : ∀ d : (V ⊓ Subgroup.centralizer (N : Set A) : Subgroup A),
      ξ.character ⟨(d : A), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : A), hD d.property⟩ / (β.degree : ℂ)) :
    ∀ c : (V ⊓ Z : Subgroup A),
      β.character (Subgroup.inclusion ((inf_le_inf_left V hZ).trans hD) c) =
        (β.degree : ℂ) * ν.character c := by
  intro c
  have hscalar := character_restriction_eq_degree_mul_of_central_above V (V ⊓ Z)
    inf_le_left hcentral ξ ν hAbove c
  have hn := hnormalized ⟨(c : A), c.property.1, hZ c.property.2⟩
  change ξ.character (Subgroup.inclusion inf_le_left c) / (ξ.degree : ℂ) =
    β.character (Subgroup.inclusion ((inf_le_inf_left V hZ).trans hD) c) /
      (β.degree : ℂ) at hn
  have hξ : (ξ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.degree_pos.ne'
  have hβ : (β.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr β.degree_pos.ne'
  have hn' : β.character (Subgroup.inclusion ((inf_le_inf_left V hZ).trans hD) c) /
      (β.degree : ℂ) = ν.character c := by
    rw [← hn, hscalar]
    field_simp
  simpa only [mul_comm] using (div_eq_iff hβ).mp hn'

variable [Finite A]

/-- The lower central constituent is an actual nonzero intertwiner,
derived from orthogonality and the positive scalar multiplicity. -/
theorem lower_constituent_of_normalized_restriction
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup A))
    (hcentral : ∀ c : (V ⊓ Z : Subgroup A),
      Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hnormalized : ∀ d : (V ⊓ Subgroup.centralizer (N : Set A) : Subgroup A),
      ξ.character ⟨(d : A), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : A), hD d.property⟩ / (β.degree : ℂ)) :
    ∃ f : Representation.IntertwiningMap ν.representation
      (β.representation.comp (Subgroup.inclusion ((inf_le_inf_left V hZ).trans hD))), f ≠ 0 := by
  let : Fintype A := Fintype.ofFinite A
  apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner ν.representation
    (β.representation.comp (Subgroup.inclusion ((inf_le_inf_left V hZ).trans hD)))).mp
  change characterInnerProduct ν.character
    (fun c => β.character (Subgroup.inclusion ((inf_le_inf_left V hZ).trans hD) c)) ≠ 0
  simp_rw [lower_scalar_of_normalized_restriction V U Z N hD hZ ξ β ν hcentral hAbove hnormalized]
  have hself : characterInnerProduct ν.character ν.character = 1 := by
    simpa using inner_irreducible (V ⊓ Z) ν ν
  have hscale : characterInnerProduct ν.character (fun c => (β.degree : ℂ) * ν.character c) =
      (β.degree : ℂ) * characterInnerProduct ν.character ν.character := by
    unfold characterInnerProduct
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hscale, hself, mul_one]
  exact Nat.cast_ne_zero.mpr β.degree_pos.ne'

variable [Fintype A] [V.Normal] [Z.Normal]
  (hUV : U ≤ V) (hA : V ⊔ Z = ⊤)

/-- The lower induced irreducible constructed from the normalized matched
restriction and only the upper central constituent. -/
def lowerProductInducedOfNormalized
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup A))
    (hcentral : ∀ c : (V ⊓ Z : Subgroup A),
      Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : (V ⊓ Z : Subgroup A), ν.character (normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V)
    (hnormalized : ∀ d : (V ⊓ Subgroup.centralizer (N : Set A) : Subgroup A),
      ξ.character ⟨(d : A), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : A), hD d.property⟩ / (β.degree : ℂ)) :
    OrdinaryIrreducibleCharacter (U ⊔ Z : Subgroup A) :=
  lowerProductInduced V U hUV Z ((inf_le_inf_left V hZ).trans hD) β ν hcentral
    (lower_constituent_of_normalized_restriction V U Z N hD hZ ξ β ν hcentral hAbove hnormalized)
    hinertia

theorem lowerProductInducedOfNormalized_character
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup A))
    (hcentral : ∀ c : (V ⊓ Z : Subgroup A),
      Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : (V ⊓ Z : Subgroup A), ν.character (normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V)
    (hnormalized : ∀ d : (V ⊓ Subgroup.centralizer (N : Set A) : Subgroup A),
      ξ.character ⟨(d : A), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : A), hD d.property⟩ / (β.degree : ℂ)) :
    (lowerProductInducedOfNormalized V U Z N hD hZ hUV ξ β ν hcentral hAbove hinertia
      hnormalized).character = inducedCharacterFunction (U.subgroupOf (U ⊔ Z))
        (characterInSubgroup U (U ⊔ Z) le_sup_left β).character :=
  lowerProductInduced_character _ _ _ _ _ _ _ _ _ _

/-- The normalized common-centralizer conclusion now requires only the
upper central constituent. The lower constituent and both actual induced
irreducibles are constructed from the other source hypotheses. -/
theorem normalized_induced_of_upper_constituent
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup A))
    (hcentral : ∀ c : (V ⊓ Z : Subgroup A),
      Subgroup.inclusion inf_le_left c ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : A,
      (∀ c : (V ⊓ Z : Subgroup A), ν.character (normalConjugation (V ⊓ Z) x c) =
        ν.character c) → x ∈ V)
    (hnormalized : ∀ d : (V ⊓ Subgroup.centralizer (N : Set A) : Subgroup A),
      ξ.character ⟨(d : A), d.property.1⟩ / (ξ.degree : ℂ) =
        β.character ⟨(d : A), hD d.property⟩ / (β.degree : ℂ))
    (t : Subgroup.centralizer (N : Set A)) :
    (ordinaryInducedOfCentralAbove V (V ⊓ Z) inf_le_left hcentral ξ ν hAbove hinertia).character
        (t : A) /
      ((ordinaryInducedOfCentralAbove V (V ⊓ Z) inf_le_left hcentral ξ ν hAbove hinertia).degree : ℂ) =
    (lowerProductInducedOfNormalized V U Z N hD hZ hUV ξ β ν hcentral hAbove hinertia hnormalized).character
        (centralizerIntoProduct V U Z N hD hA hZ t) /
      ((lowerProductInducedOfNormalized V U Z N hD hZ hUV ξ β ν hcentral hAbove hinertia hnormalized).degree : ℂ) :=
  normalized_central_induced V U Z N hUV hD hA hZ ξ β ν hcentral hAbove
    (lower_constituent_of_normalized_restriction V U Z N hD hZ ξ β ν hcentral hAbove hnormalized)
    hinertia hnormalized t

end Feit.NormalBase
