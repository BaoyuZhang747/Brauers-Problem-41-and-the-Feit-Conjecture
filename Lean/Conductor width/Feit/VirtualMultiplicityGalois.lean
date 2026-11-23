import Feit.VirtualMultiplicityScalarExtension
import Feit.VirtualMultiplicityNaturality
import Feit.VirtualMultiplicityCharacter
import Feit.VirtualDeterminantGalois

/-!
# Coefficient Galois naturality of actual virtual multiplicity

The quotient Hom trace is transported through the canonical Hom base-change
equivalence. Actual equivalences remove the choices of coefficient realization.
The result extends additively over the integral irreducible character lattice.
-/

noncomputable section
open scoped Classical
namespace Feit.VirtualMultiplicity

section Embedding
variable {K L G m n : Type*} [Field K] [Field L] [Group G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (N : Subgroup G) [N.Normal] [Fintype N]

theorem character_scalarEmbedding (φ : K →+* L)
    (R : Representation K G (m → K)) (S : Representation K G (n → K))
    (q : G ⧸ N) :
    (representation N (coordinateScalarExtension φ R)
      (coordinateScalarExtension φ S)).character q =
      φ ((representation N R S).character q) := by
  let : Algebra K L := φ.toAlgebra
  exact character_scalarExtension N R S q

end Embedding

variable {G : Type*} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (h : BrauerRealisationInput G)
  (ρ : OrdinaryIrreducibleCharacter G)
  [Representation.IsIrreducible (ρ.representation.comp N.subtype)]

/-- The closure value of a genuine multiplicity trace is the trace of the
actual coefficient-field Hom representation. -/
theorem closureCharacter_irreducibleTerm (χ : Irr G) (q : G ⧸ N) :
    VirtualCharacter.closureCharacter (irreducibleTerm N ρ.representation χ) q =
      (representation N (h.realise ρ).representation
        (h.realise χ.realization).representation).character q := by
  let : Fintype N := Fintype.ofFinite N
  apply Subtype.ext
  rw [VirtualCharacter.closureCharacter_coe, irreducibleTerm_character]
  have he := congrFun (character_congr N (h.realise ρ).equivalence
    (h.realise χ.realization).equivalence) q
  have ht := character_scalarEmbedding N cyclotomicClosure.subtype
    (h.realise ρ).representation (h.realise χ.realization).representation q
  rw [ht] at he
  exact he

/-- The Galois-conjugate multiplicity trace follows from the actual Hom
scalar-extension square, rather than from a character transformation premise. -/
theorem irreducibleTerm_galois_trace
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) (q : G ⧸ N) :
    (representation N (ρ.coefficientConjugate h σ).representation
      (Irr.galoisConjugate h σ χ).realization.representation).character q =
      (σ (VirtualCharacter.closureCharacter
        (irreducibleTerm N ρ.representation χ) q) : ℂ) := by
  let : Fintype N := Fintype.ofFinite N
  let eχ : Representation.Equiv
      (Irr.galoisConjugate h σ χ).realization.representation
      (χ.realization.coefficientConjugate h σ).representation :=
    OrdinaryIrreducibleCharacter.representationEquivOfCharacterEq
      (Irr.galoisConjugate h σ χ).realization_character
  rw [congrFun (character_congr N
    (Representation.Equiv.refl (ρ.coefficientConjugate h σ).representation) eχ) q]
  change (representation N
    (coordinateScalarExtension (cyclotomicClosure.subtype.comp σ.toRingHom)
      (h.realise ρ).representation)
    (coordinateScalarExtension (cyclotomicClosure.subtype.comp σ.toRingHom)
      (h.realise χ.realization).representation)).character q = _
  rw [character_scalarEmbedding, closureCharacter_irreducibleTerm N h ρ]
  rfl

/-- Galois conjugation commutes with the constructed integral multiplicity map. -/
theorem characterMap_galois (hQ : BrauerRealisationInput (G ⧸ N))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    [Representation.IsIrreducible ((ρ.coefficientConjugate h σ).representation.comp N.subtype)]
    (β : VirtualCharacter G) :
    VirtualCharacter.galois hQ σ (characterMap N ρ.representation β) =
      characterMap N (ρ.coefficientConjugate h σ).representation
        (VirtualCharacter.galois h σ β) := by
  apply VirtualCharacter.character_injective
  funext q
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β γ hβ hγ =>
    simp only [map_add, VirtualCharacter.galois_add, VirtualCharacter.character_add,
      Pi.add_apply] at *
    rw [hβ, hγ]
  | single χ n =>
    rw [VirtualCharacter.character_galois, VirtualCharacter.galois_single]
    have hc : VirtualCharacter.closureCharacter
        (characterMap N ρ.representation (Finsupp.single χ n)) q =
        (n : cyclotomicClosure) * VirtualCharacter.closureCharacter
          (irreducibleTerm N ρ.representation χ) q := by
      apply Subtype.ext
      simp [characterMap_single, VirtualCharacter.character_zsmul, zsmul_eq_mul]
    rw [hc]
    rw [characterMap_single, VirtualCharacter.character_zsmul, irreducibleTerm_character]
    simp only [map_mul, map_intCast, IntermediateField.coe_mul,
      Pi.smul_apply, zsmul_eq_mul]
    rw [irreducibleTerm_galois_trace N h ρ]
    norm_cast

end Feit.VirtualMultiplicity
