import Feit.NormalInductionCriterion
import Feit.MixedTensorFixedness

/-!
# The induced fixedness and field step of the normal-base reduction

Actual paired projective matrices and their common returns give mixed
fixedness. The proved normal-subgroup induction criterion then gives the
full induced stabilizer identity, including the implication that fixing the
lower induced function fixes the lower normal-character field.

The final field theorem takes actual ordinary induced characters and their
literal induction formulas. Their construction and irreducibility are an
explicit remaining induction-realization boundary, not hidden in fixedness
or field-equality inputs.
-/

noncomputable section

namespace Feit.NormalBaseCompositum

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum Feit.MixedTensorFixedness
open Feit.NormalInductionCriterion

universe u

/-- Common conjugators can be indexed by an actual group homomorphism,
without replacing that group by its image subgroup. -/
theorem induced_fixed_iff_common_conjugator
    {G Z : Type u} [Group G] [Finite G] [Group Z]
    (H : Subgroup G) [H.Normal] (zmap : Z →* G)
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * zmap z)
    (χ : OrdinaryIrreducibleCharacter H) (R : CyclotomicCharacterRealisation χ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ g, σ (inducedCharacterFunctionOver H χ.closureCharacter g) =
      inducedCharacterFunctionOver H χ.closureCharacter g) ↔
      ∃ z : Z, ∀ h, σ (χ.closureCharacter h) =
        χ.closureCharacter (normalConjugation H (zmap z) h) := by
  rw [cyclotomic_induced_fixed_iff_conjugate H χ R σ]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, z, hfactor⟩ := cover x
    have hfactor' : x = zmap z * (normalConjugation H (zmap z) n : G) := by
      rw [hfactor]
      simp [mul_assoc]
    rw [hfactor'] at hx
    refine ⟨z, fun h => (hx h).trans ?_⟩
    apply Subtype.ext
    exact congrFun (conjugate_character_mul_right H χ (zmap z)
      (normalConjugation H (zmap z) n)) h
  · rintro ⟨z, hz⟩
    exact ⟨zmap z, hz⟩

variable {A D Z Q N M ι ν κ : Type u}
  [Group A] [Finite A] [Group D] [Finite D] [Group Z] [Group Q]
  [Monoid N] [Group M] [Finite M]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype ν] [DecidableEq ν] [Nonempty ν]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {V : Subgroup A} [V.Normal] {U : Subgroup D} [U.Normal]
  {f : Q → Q → cyclotomicClosureˣ} {B : Q → (Matrix κ κ cyclotomicClosure)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure))}

/-- Prescribed actual ordinary inducing characters and their actual
cyclotomic realizations, together with literal trace affordances. -/
structure InducingCharacters
    (S : QuotientTensorSystem closureInclusion f B hB V N ι)
    (T : QuotientTensorSystem closureInclusion f B hB U M ν) where
  upper : OrdinaryIrreducibleCharacter V
  lower : OrdinaryIrreducibleCharacter U
  normal : OrdinaryIrreducibleCharacter M
  upper_realisation : CyclotomicCharacterRealisation upper
  lower_realisation : CyclotomicCharacterRealisation lower
  upper_affords : ∀ v, upper.character v = (S.tensorTrace v : ℂ)
  lower_affords : ∀ u, lower.character u = (T.tensorTrace u : ℂ)
  normal_affords : ∀ m, T.normalRepresentation.character m = normal.character m

/-- Actual common conjugators, product factorizations, and literal paired
matrix domain returns. No character fixedness statement is a field. -/
structure ConjugationFamily
    (S : QuotientTensorSystem closureInclusion f B hB V N ι)
    (T : QuotientTensorSystem closureInclusion f B hB U M ν) (Z : Type u) [Group Z] where
  upperMap : Z →* A
  lowerMap : Z →* D
  upper_cover : ∀ a : A, ∃ v : V, ∃ z : Z, a = (v : A) * upperMap z
  lower_cover : ∀ d : D, ∃ u : U, ∃ z : Z, d = (u : D) * lowerMap z
  returns : Z → PairedDomainReturn S T
  upper_conjugation : ∀ z, (returns z).upperDomain = normalConjugation V (upperMap z)
  lower_conjugation : ∀ z, (returns z).lowerDomain = normalConjugation U (lowerMap z)

variable (S : QuotientTensorSystem closureInclusion f B hB V N ι)
  (T : QuotientTensorSystem closureInclusion f B hB U M ν)

namespace InducingCharacters

variable (C : InducingCharacters S T)

omit [Finite M] [Nonempty ι] [Nonempty ν] [Nonempty κ] [V.Normal] [U.Normal] in
theorem upper_closure_trace (v : V) : C.upper.closureCharacter v = S.tensorTrace v := by
  apply Subtype.ext
  exact C.upper_affords v

omit [Finite M] [Nonempty ι] [Nonempty ν] [Nonempty κ] [V.Normal] [U.Normal] in
theorem lower_closure_trace (u : U) : C.lower.closureCharacter u = T.tensorTrace u := by
  apply Subtype.ext
  exact C.lower_affords u

omit [Finite M] [Nonempty ι] [Nonempty ν] [Nonempty κ] [V.Normal] [U.Normal] in
/-- The homogeneous lower restriction follows from the tensor product itself. -/
theorem lower_normal_character (hB1 : B 1 = 1) (m : M) :
    C.lower.character (T.normalEmbedding m) = (Fintype.card κ : ℂ) * C.normal.character m := by
  rw [C.lower_affords]
  exact (T.tensorTrace_normal hB1 m).trans (congrArg ((Fintype.card κ : ℂ) * ·) (C.normal_affords m))

omit [Nonempty ι] [Nonempty ν] [Nonempty κ] [V.Normal] [U.Normal] in
theorem lower_normal_closure (hB1 : B 1 = 1) (m : M) :
    C.lower.closureCharacter (T.normalEmbedding m) =
      (Fintype.card κ : cyclotomicClosure) * C.normal.closureCharacter m := by
  apply Subtype.ext
  exact C.lower_normal_character S T hB1 m

end InducingCharacters

omit [Finite M] [Nonempty κ] in
/-- The mixed fixedness criterion now refers to the prescribed inducing
characters, obtained from the actual tensor matrices by trace affordance. -/
theorem mixed_ordinary_iff
    (C : InducingCharacters S T) (F : ConjugationFamily S T Z) (hB1 : B 1 = 1)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (R : PairedReturn S T σ.toRingEquiv) (z : Z) :
    (∀ v, σ (C.upper.closureCharacter v) =
      C.upper.closureCharacter (normalConjugation V (F.upperMap z) v)) ↔
    ∀ u, σ (C.lower.closureCharacter u) =
      C.lower.closureCharacter (normalConjugation U (F.lowerMap z) u) := by
  simpa only [C.upper_closure_trace S T, C.lower_closure_trace S T,
    F.upper_conjugation, F.lower_conjugation, AlgEquiv.coe_ringEquiv] using
    paired_mixedness S T hB1 σ.toRingEquiv R (F.returns z)

omit [Nonempty ι] [Nonempty ν] in
/-- Fixing the lower induced function forces fixing the lower normal field.
The proof extracts an actual conjugator, uses its trivial normal action,
and cancels the positive tensor multiplicity. -/
theorem lower_induced_fixed_forces_normal_field
    (C : InducingCharacters S T) (F : ConjugationFamily S T Z) (hB1 : B 1 = 1)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ d, σ (inducedCharacterFunctionOver U C.lower.closureCharacter d) =
      inducedCharacterFunctionOver U C.lower.closureCharacter d) :
    FixesFieldInCyclotomicClosure C.normal.field σ := by
  obtain ⟨z, hz⟩ := (induced_fixed_iff_common_conjugator U F.lowerMap F.lower_cover
    C.lower C.lower_realisation σ).mp hfix
  apply (C.normal.fixes_field_iff_fixes_closureCharacter σ).mpr
  intro m
  have hconj : normalConjugation U (F.lowerMap z) (T.normalEmbedding m) = T.normalEmbedding m := by
    rw [← F.lower_conjugation z]
    exact (F.returns z).lower_normal m
  have hh := hz (T.normalEmbedding m)
  rw [hconj, C.lower_normal_closure S T hB1 m, map_mul, map_natCast] at hh
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hh

/-- The full stabilizer identity in `red:normal-base` follows from the raw
paired returns. It is proved for literal induced closure-valued functions,
without assuming their irreducibility or a fixedness correspondence. -/
theorem induced_fixedness_iff
    (C : InducingCharacters S T) (F : ConjugationFamily S T Z) (hB1 : B 1 = 1)
    (returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure C.normal.field σ → Nonempty (PairedReturn S T σ.toRingEquiv))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ d, σ (inducedCharacterFunctionOver U C.lower.closureCharacter d) =
      inducedCharacterFunctionOver U C.lower.closureCharacter d) ↔
    FixesFieldInCyclotomicClosure C.normal.field σ ∧
      ∀ a, σ (inducedCharacterFunctionOver V C.upper.closureCharacter a) =
        inducedCharacterFunctionOver V C.upper.closureCharacter a := by
  constructor
  · intro hfix
    have hfield := lower_induced_fixed_forces_normal_field S T C F hB1 σ hfix
    obtain ⟨R⟩ := returns σ hfield
    refine ⟨hfield, ?_⟩
    obtain ⟨z, hz⟩ := (induced_fixed_iff_common_conjugator U F.lowerMap F.lower_cover
      C.lower C.lower_realisation σ).mp hfix
    apply (induced_fixed_iff_common_conjugator V F.upperMap F.upper_cover
      C.upper C.upper_realisation σ).mpr
    exact ⟨z, (mixed_ordinary_iff S T C F hB1 σ R z).mpr hz⟩
  · rintro ⟨hfield, hfix⟩
    obtain ⟨R⟩ := returns σ hfield
    obtain ⟨z, hz⟩ := (induced_fixed_iff_common_conjugator V F.upperMap F.upper_cover
      C.upper C.upper_realisation σ).mp hfix
    apply (induced_fixed_iff_common_conjugator U F.lowerMap F.lower_cover
      C.lower C.lower_realisation σ).mpr
    exact ⟨z, (mixed_ordinary_iff S T C F hB1 σ R z).mp hz⟩

/-- A literal complex induction affordance identifies the closure-valued
character with the closure induction sum, by injectivity of the inclusion. -/
theorem closure_induction_affords
    {G : Type u} [Group G] [Finite G] (H : Subgroup G)
    (χ : OrdinaryIrreducibleCharacter H) (Ξ : OrdinaryIrreducibleCharacter G)
    (hΞ : Ξ.character = inducedCharacterFunction H χ.character) (g : G) :
    Ξ.closureCharacter g = inducedCharacterFunctionOver H χ.closureCharacter g := by
  apply Subtype.ext
  rw [OrdinaryIrreducibleCharacter.closureCharacter_coe,
    cyclotomic_inducedCharacterFunction_coe]
  exact congrFun hΞ g

/-- The ordinary field compositum in `red:normal-base`, conditional on actual
ordinary induced characters with their literal induction formulas. All
fixedness and field relations are derived from paired matrix returns. -/
theorem induced_field_compositum
    (C : InducingCharacters S T) (F : ConjugationFamily S T Z) (hB1 : B 1 = 1)
    (returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure C.normal.field σ → Nonempty (PairedReturn S T σ.toRingEquiv))
    (Ξ : OrdinaryIrreducibleCharacter A) (Ψ : OrdinaryIrreducibleCharacter D)
    (hΞ : Ξ.character = inducedCharacterFunction V C.upper.character)
    (hΨ : Ψ.character = inducedCharacterFunction U C.lower.character) :
    Ψ.field = C.normal.field ⊔ Ξ.field := by
  have hΞK := closure_induction_affords V C.upper Ξ hΞ
  have hΨK := closure_induction_affords U C.lower Ψ hΨ
  obtain ⟨m, hm, hΞΨ, hα⟩ := exists_common_cyclotomicField
    (Ξ.hasCyclotomicConductor.sup Ψ.hasCyclotomicConductor) C.normal.hasCyclotomicConductor
  have hΞm : Ξ.field ≤ cyclotomicField m := le_sup_left.trans hΞΨ
  have hΨm : Ψ.field ≤ cyclotomicField m := le_sup_right.trans hΞΨ
  apply characterField_eq_sup_of_closure_fixedness
    Ξ.character Ψ.character C.normal.character hm hΞm hΨm hα
  · intro σ hfix
    have hfixI : ∀ d, σ (inducedCharacterFunctionOver U C.lower.closureCharacter d) =
        inducedCharacterFunctionOver U C.lower.closureCharacter d := by
      have hfixK : ∀ d, σ (Ψ.closureCharacter d) = Ψ.closureCharacter d := by
        simpa only [OrdinaryIrreducibleCharacter.closureCharacter] using hfix
      simpa only [← hΨK] using hfixK
    exact (C.normal.fixes_field_iff_fixes_closureCharacter σ).mp
      (lower_induced_fixed_forces_normal_field S T C F hB1 σ hfixI)
  · intro σ hαfix
    have hfield := (C.normal.fixes_field_iff_fixes_closureCharacter σ).mpr hαfix
    have hi := induced_fixedness_iff S T C F hB1 returns σ
    have hiK : (∀ d, σ (Ψ.closureCharacter d) = Ψ.closureCharacter d) ↔
        ∀ a, σ (Ξ.closureCharacter a) = Ξ.closureCharacter a := by
      simpa only [hfield, true_and, ← hΞK, ← hΨK] using hi
    simpa only [OrdinaryIrreducibleCharacter.closureCharacter] using hiK

end Feit.NormalBaseCompositum
