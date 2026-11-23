import Feit.ConductorWidthUnitaryLemma
import Feit.ConductorWidthUnitaryCode
import Feit.ConductorWidthSharpPrimes

/-! Unconditional applications of the actual unitary construction.
The coordinate characters and their quadratic value laws are proved inputs
from this development, not parameters of either manuscript conclusion. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary
open ConductorWidth ConductorWidth.CodeProduct ConjectureE

def primitiveCodeCharacter {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hp : ∀ i, Admissible (p i))
    (B : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    OrdinaryIrreducibleCharacter
      (codeSubgroup (fun i => Outer (p i)) (fun i => parity (p i)) B) :=
  codeOrdinary (fun i => Outer (p i)) (fun i => parity (p i)) B
    (fun i => eta (p i) (hp i)) (fun i => eta_kernel_restriction_irreducible (p i) (hp i))

/-- Theorem B for the literal group and character constructed in the proof. -/
theorem primitive_code_construction {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime]
    (hp : ∀ i, Admissible (p i)) (hinj : Function.Injective p)
    (B : Submodule (ZMod 2) (Fin n → ZMod 2)) (hB : Code.FullSupport B) :
    let χ := primitiveCodeCharacter p hp B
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
  exact unitary_code_construction p hp hinj B hB
    (fun i => eta (p i) (hp i)) (fun i => gaussRoot (p i))
    (fun i => eta_kernel_restriction_irreducible (p i) (hp i))
    (fun i => eta_degree (p i) (hp i)) (fun i => eta_value_parity (p i) (hp i))
    (fun i => eta_nonzero_odd (p i) (hp i)) (fun i => gaussRoot_mem_cyclotomic (p i))
    (fun i => gaussRoot_not_rational (p i) (hp i)) (fun i => by
      rw [gaussRoot_square (p i) (hp i)]
      exact neg_mem (natCast_mem _ _))

theorem primitive_sharp_construction {t : ℕ} (ht : 0 < t) (p : Fin t → ℕ)
    [∀ i, Fact (p i).Prime]
    (hmod : ∀ i, p i % 12 = 7) (hinj : Function.Injective p) :
    ∃ B : Submodule (ZMod 2) (Fin t → ZMod 2),
      let χ := primitiveCodeCharacter p (fun i => Or.inr (hmod i)) B
      Code.FullSupport B ∧ χ.IsPrimitive ∧ Function.Injective χ.representation ∧
      Odd (characterConductor χ.character) ∧ Squarefree (characterConductor χ.character) ∧
      (characterConductor χ.character).primeFactors.card = t ∧
      cyclicWidth χ.character = Nat.log2 (t + 1) ∧
      width χ.character = Nat.log2 (t + 1) ∧
      fieldWidth χ.character = Nat.log2 (t + 1) ∧
      Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Nat.log2 (t + 1) := by
  exact unitary_sharp_construction ht p hmod hinj
    (fun i => eta (p i) (Or.inr (hmod i))) (fun i => gaussRoot (p i))
    (fun i => eta_kernel_restriction_irreducible (p i) (Or.inr (hmod i)))
    (fun i => eta_degree (p i) (Or.inr (hmod i)))
    (fun i => eta_value_parity (p i) (Or.inr (hmod i)))
    (fun i => eta_nonzero_odd (p i) (Or.inr (hmod i)))
    (fun i => gaussRoot_mem_cyclotomic (p i))
    (fun i => gaussRoot_not_rational (p i) (Or.inr (hmod i))) (fun i => by
      rw [gaussRoot_square (p i) (Or.inr (hmod i))]
      exact neg_mem (natCast_mem _ _))

/-- The existence clause of Theorem A, with an actual finite group and
ordinary irreducible character and no reference or character-existence input. -/
theorem primitive_sharpness (t : ℕ) (ht : 0 < t) :
    ∃ (G : Type) (gG : Group G), letI := gG
      ∃ (fG : Finite G), letI := fG
      ∃ χ : OrdinaryIrreducibleCharacter G,
        χ.IsPrimitive ∧ Function.Injective χ.representation ∧
        Odd (characterConductor χ.character) ∧ Squarefree (characterConductor χ.character) ∧
        (characterConductor χ.character).primeFactors.card = t ∧
        cyclicWidth χ.character = Nat.log2 (t + 1) ∧
        width χ.character = Nat.log2 (t + 1) ∧
        fieldWidth χ.character = Nat.log2 (t + 1) ∧
        Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Nat.log2 (t + 1) := by
  obtain ⟨p, hinj, hprime⟩ := exists_distinct_primes_seven_mod_twelve t
  letI : ∀ i, Fact (p i).Prime := fun i => ⟨(hprime i).1⟩
  obtain ⟨B, _, h⟩ := primitive_sharp_construction ht p (fun i => (hprime i).2) hinj
  exact ⟨codeSubgroup (fun i => Outer (p i)) (fun i => parity (p i)) B,
    inferInstance, inferInstance,
    primitiveCodeCharacter p (fun i => Or.inr (hprime i).2) B, h⟩

end Feit.ConductorWidthUnitary
