import Feit.VirtualMultiplicity

/-!
# The integral virtual quotient multiplicity character

Each irreducible input has either zero or irreducible quotient multiplicity.
Extending that construction integrally gives an actual virtual character of
the quotient. Its virtual degree is the normal-subgroup character pairing;
in particular the manuscript's multiplicity-one hypothesis implies degree one.
-/

noncomputable section
open scoped Classical BigOperators
namespace Feit

namespace VirtualCharacter

variable {G : Type*} [Group G]

/-- Evaluation of the literal virtual trace is additive in the virtual character. -/
def characterAddHom : VirtualCharacter G →+ (G → ℂ) where
  toFun := character
  map_zero' := character_zero
  map_add' := character_add

@[simp] theorem character_zsmul (n : ℤ) (v : VirtualCharacter G) :
    character (n • v) = n • character v :=
  characterAddHom.map_zsmul n v

@[simp] theorem character_one (v : VirtualCharacter G) :
    character v 1 = (degree v : ℂ) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n => simp

end VirtualCharacter

namespace VirtualMultiplicity

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup G) [N.Normal] (R : Representation ℂ G V)
  [Representation.IsIrreducible (R.comp N.subtype)]

/-- The genuine quotient multiplicity character of one irreducible input. -/
def irreducibleTerm (χ : Irr G) : VirtualCharacter (G ⧸ N) :=
  if h : ∃ f : Space N R χ.realization.representation, f ≠ 0 then
    letI : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
    Finsupp.single (Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation
      (representation N R χ.realization.representation)
      (representation_irreducible N R χ.realization.representation h))) 1
  else 0

/-- Its values are precisely the trace of the constructed Hom action, also when zero. -/
theorem irreducibleTerm_character (χ : Irr G) :
    VirtualCharacter.character (irreducibleTerm N R χ) =
      (representation N R χ.realization.representation).character := by
  unfold irreducibleTerm
  split_ifs with h
  · simp [Irr.coe_ofOrdinary]
  · have hf : ∀ f : Space N R χ.realization.representation, f = 0 := by
      intro f
      by_contra hn
      exact h ⟨f, hn⟩
    let : Subsingleton (Space N R χ.realization.representation) :=
      ⟨fun f k => (hf f).trans (hf k).symm⟩
    funext q
    rw [VirtualCharacter.character_zero]
    change 0 = LinearMap.trace ℂ _ (representation N R χ.realization.representation q)
    rw [Subsingleton.elim (representation N R χ.realization.representation q) 0, map_zero]

/-- The actual additive multiplicity map on integral virtual character lattices. -/
def characterMap : VirtualCharacter G →+ VirtualCharacter (G ⧸ N) where
  toFun β := β.sum fun χ n => n • irreducibleTerm N R χ
  map_zero' := by simp
  map_add' β γ := Finsupp.sum_add_index' (by simp) (by intros; exact add_smul _ _ _)

@[simp] theorem characterMap_single (χ : Irr G) (n : ℤ) :
    characterMap N R (Finsupp.single χ n) = n • irreducibleTerm N R χ := by
  change (Finsupp.single χ n).sum (fun ψ z => z • irreducibleTerm N R ψ) = _
  exact Finsupp.sum_single_index (by simp)

/-- The virtual character is the integral sum of actual Hom-action traces. -/
theorem characterMap_character (β : VirtualCharacter G) (q : G ⧸ N) :
    VirtualCharacter.character (characterMap N R β) q =
      β.sum (fun χ n => (n : ℂ) *
        (representation N R χ.realization.representation).character q) := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β γ hβ hγ =>
    rw [map_add, VirtualCharacter.character_add]
    change VirtualCharacter.character (characterMap N R β) q +
      VirtualCharacter.character (characterMap N R γ) q = _
    rw [hβ, hγ, Finsupp.sum_add_index' (by simp)
      (by intros; simp [add_mul])]
  | single χ n =>
    rw [characterMap_single, VirtualCharacter.character_zsmul, irreducibleTerm_character]
    simp [Finsupp.sum_single_index, zsmul_eq_mul]

omit [N.Normal] in
private theorem pairing_sum (θ : N → ℂ) (β : VirtualCharacter G) :
    characterInnerProduct θ (fun n : N => VirtualCharacter.character β n) =
      β.sum (fun χ z => (z : ℂ) * characterInnerProduct θ (fun n : N => χ n)) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [characterInnerProduct]
  | add β γ hβ hγ =>
    simp only [VirtualCharacter.character_add, Pi.add_apply]
    have hadd : characterInnerProduct θ
        (fun n : N => VirtualCharacter.character β n + VirtualCharacter.character γ n) =
        characterInnerProduct θ (fun n : N => VirtualCharacter.character β n) +
          characterInnerProduct θ (fun n : N => VirtualCharacter.character γ n) := by
      unfold characterInnerProduct
      simp [add_mul, Finset.sum_add_distrib, mul_add]
    rw [hadd, hβ, hγ, Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
  | single χ z =>
    simp only [VirtualCharacter.character_single]
    rw [Finsupp.sum_single_index (by simp)]
    unfold characterInnerProduct
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

/-- Virtual multiplicity degree is exactly the source's normal character pairing. -/
theorem degree_eq_pairing (β : VirtualCharacter G) :
    (VirtualCharacter.degree (characterMap N R β) : ℂ) =
      characterInnerProduct (Representation.character (R.comp N.subtype))
        (fun n : N => VirtualCharacter.character β n) := by
  rw [← VirtualCharacter.character_one, characterMap_character, pairing_sum]
  apply Finsupp.sum_congr
  intro χ _
  rw [character_one]
  congr 2
  funext n
  exact congrFun χ.realization_character (n : G)

/-- The pairing-one hypothesis yields virtual degree one; it is not assumed separately. -/
theorem degree_one (β : VirtualCharacter G)
    (hβ : characterInnerProduct (Representation.character (R.comp N.subtype))
      (fun n : N => VirtualCharacter.character β n) = 1) :
    VirtualCharacter.degree (characterMap N R β) = 1 := by
  have h := degree_eq_pairing N R β
  rw [hβ] at h
  exact_mod_cast h

end VirtualMultiplicity
end Feit
