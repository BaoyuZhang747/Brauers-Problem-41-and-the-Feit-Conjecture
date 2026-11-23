import Feit.ConductorWidthUnitaryCodeInputs
import Feit.ConductorWidthSharpConstruction

/-! The original SU3 graph-extension coordinates in the code construction.
Every structural hypothesis is discharged for the actual matrix groups.
The concrete small character, its irreducible restriction, degree, and
value-field identities remain explicit local mathematical hypotheses.
These theorems alone do not assert existence of that character. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidth ConductorWidth.CodeProduct ConjectureE
open scoped BigOperators

theorem unitary_code_construction {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime]
    (hp : ∀ i, Admissible (p i)) (hinj : Function.Injective p)
    (B : Submodule (ZMod 2) (Fin n → ZMod 2)) (hB : Code.FullSupport B)
    (η : ∀ i, OrdinaryIrreducibleCharacter (Outer (p i))) (z : Fin n → ℂ)
    (hη : ∀ i, Representation.IsIrreducible
      ((η i).representation.comp (parity (p i)).ker.subtype))
    (hd : ∀ i, (η i).degree = p i * (p i - 1))
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a =
      (r : ℂ) * z i ^ ((parity (p i) a).toAdd).val)
    (ho : ∀ i, ∃ a : Outer (p i), parity (p i) a =
      Multiplicative.ofAdd (1 : ZMod 2) ∧ (η i).character a ≠ 0)
    (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ))
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ)) :
    let χ := codeOrdinary (fun i => Outer (p i)) (fun i => parity (p i)) B η hη
    χ.IsPrimitive ∧ Function.Injective χ.representation ∧
    characterConductor χ.character = ∏ i, p i ∧
    width χ.character = Code.coveringDimension B ∧
    cyclicWidth χ.character = Code.coveringDimension B ∧
    fieldWidth χ.character = Module.finrank (ZMod 2) B ∧
    Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Module.finrank (ZMod 2) B ∧
    Set.range (fun g : codeSubgroup (fun i => Outer (p i)) (fun i => parity (p i)) B =>
      conductor (valueField χ.character g)) =
      Set.range (fun b : B => Code.supportProduct p b.val) ∧
    ∃ g : codeSubgroup (fun i => Outer (p i)) (fun i => parity (p i)) B, ∃ w : ℂ,
      g ∈ (normalMap (fun i => Outer (p i)) (fun i => parity (p i)) B).range ∧
      orderOf g = characterConductor χ.character ∧ orderOf w = orderOf g ∧
      HasScalar χ.representation g w ∧
      ∀ k : ℤ, ∃ r : ℚ, χ.character (g ^ k) = (r : ℂ) := by
  letI : ∀ i, IsSimpleGroup ((parity (p i)).ker) := fun i => base_simple (p i) (hp i)
  exact code_construction (fun i => Outer (p i)) (fun i => parity (p i)) B hB η z hη
    (base_pairwise_nonisomorphic p hp hinj) (fun i => base_nonabelian (p i) (hp i))
    (fun i => restriction_primitive (p i) (hp i) (η i) (hη i) (hd i))
    (fun i => restriction_nontrivial (p i) (hp i) (η i) (hη i) (hd i))
    (fun i => base_centralizer (p i) (hp i)) hv ho
    p (fun _ => Fact.out) hinj hmem hirr hsq (fun i => prime_dvd_base_card (p i) (hp i))

theorem unitary_sharp_construction {t : ℕ} (ht : 0 < t) (p : Fin t → ℕ)
    [∀ i, Fact (p i).Prime]
    (hmod : ∀ i, p i % 12 = 7) (hinj : Function.Injective p)
    (η : ∀ i, OrdinaryIrreducibleCharacter (Outer (p i))) (z : Fin t → ℂ)
    (hη : ∀ i, Representation.IsIrreducible
      ((η i).representation.comp (parity (p i)).ker.subtype))
    (hd : ∀ i, (η i).degree = p i * (p i - 1))
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a =
      (r : ℂ) * z i ^ ((parity (p i) a).toAdd).val)
    (ho : ∀ i, ∃ a : Outer (p i), parity (p i) a =
      Multiplicative.ofAdd (1 : ZMod 2) ∧ (η i).character a ≠ 0)
    (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ))
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ)) :
    ∃ B : Submodule (ZMod 2) (Fin t → ZMod 2),
      let χ := codeOrdinary (fun i => Outer (p i)) (fun i => parity (p i)) B η hη
      Code.FullSupport B ∧ χ.IsPrimitive ∧ Function.Injective χ.representation ∧
      Odd (characterConductor χ.character) ∧ Squarefree (characterConductor χ.character) ∧
      (characterConductor χ.character).primeFactors.card = t ∧
      cyclicWidth χ.character = Nat.log2 (t + 1) ∧
      width χ.character = Nat.log2 (t + 1) ∧
      fieldWidth χ.character = Nat.log2 (t + 1) ∧
      Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Nat.log2 (t + 1) := by
  have hp : ∀ i, Admissible (p i) := fun i => Or.inr (hmod i)
  letI : ∀ i, IsSimpleGroup ((parity (p i)).ker) := fun i => base_simple (p i) (hp i)
  exact sharp_code_construction ht (fun i => Outer (p i)) (fun i => parity (p i)) η z hη
    (base_pairwise_nonisomorphic p hp hinj) (fun i => base_nonabelian (p i) (hp i))
    (fun i => restriction_primitive (p i) (hp i) (η i) (hη i) (hd i))
    (fun i => restriction_nontrivial (p i) (hp i) (η i) (hη i) (hd i))
    (fun i => base_centralizer (p i) (hp i)) hv ho
    p (fun _ => Fact.out) hinj hmod hmem hirr hsq (fun i => prime_dvd_base_card (p i) (hp i))

end Feit.ConductorWidthUnitary
