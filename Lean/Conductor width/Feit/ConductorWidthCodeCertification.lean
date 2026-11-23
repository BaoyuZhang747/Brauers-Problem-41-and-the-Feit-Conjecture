import Feit.ConductorWidthCodePrimitiveLocal
import Feit.ConductorWidthCodeV
import Feit.ConductorWidthCodeConductors
import Feit.ConductorWidthCodeSpectrum

/-! # The full code-construction deduction from precise local inputs

This theorem proves every Theorem B conclusion for the actual parity-code
group and its actual restricted tensor character. It is an intermediate
construction theorem: the listed local unitary inputs are not discharged
here, and this theorem alone is not unconditional Theorem B.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open scoped BigOperators
open ConjectureE

universe u
theorem code_construction {n : ℕ} (A : Fin n → Type u)
    [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (π : ∀ i, A i →* Multiplicative (ZMod 2))
    (B : Submodule (ZMod 2) (Fin n → ZMod 2)) (hB : Code.FullSupport B)
    (η : ∀ i, OrdinaryIrreducibleCharacter (A i)) (z : Fin n → ℂ)
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
    [∀ i, IsSimpleGroup ((π i).ker)]
    (hne : Pairwise (fun i j => ¬ Nonempty ((π i).ker ≃* (π j).ker)))
    (hna : ∀ i, ∃ x y : (π i).ker, x * y ≠ y * x)
    (hprim : ∀ i, (OrdinaryIrreducibleCharacter.ofRepresentation
      ((η i).representation.comp (π i).ker.subtype) (hη i)).IsPrimitive)
    (hnt : ∀ i, (fun x : (π i).ker => (η i).character x.val) ≠ fun _ => 1)
    (hc : ∀ i, Subgroup.centralizer ((π i).ker : Set (A i)) = ⊥)
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧ (η i).character a ≠ 0)
    (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ))
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ))
    (hdiv : ∀ i, p i ∣ Nat.card ((π i).ker)) :
    let χ := codeOrdinary A π B η hη
    χ.IsPrimitive ∧ Function.Injective χ.representation ∧
    characterConductor χ.character = ∏ i, p i ∧
    width χ.character = Code.coveringDimension B ∧
    cyclicWidth χ.character = Code.coveringDimension B ∧
    fieldWidth χ.character = Module.finrank (ZMod 2) B ∧
    Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Module.finrank (ZMod 2) B ∧
    Set.range (fun g : codeSubgroup A π B => conductor (valueField χ.character g)) =
      Set.range (fun b : B => Code.supportProduct p b.val) ∧
    ∃ g : codeSubgroup A π B, ∃ w : ℂ,
      g ∈ (normalMap A π B).range ∧
      orderOf g = characterConductor χ.character ∧ orderOf w = orderOf g ∧
      HasScalar χ.representation g w ∧
      ∀ k : ℤ, ∃ r : ℚ, χ.character (g ^ k) = (r : ℂ) := by
  have hpf := codeOrdinary_faithful_primitive A π B η hη hne hna hprim hnt hc
  have hw := code_widths A π B η z p hη hv ho hp hinj hmem hirr hB
  refine ⟨hpf.1, hpf.2, hw.1, hw.2.1, hw.2.2,
    code_fieldWidth A π B η z hη hv hsq p hp hinj hmem hirr ho,
    code_galois_rank A π B η z hη hv ho hsq p hp hinj hmem hirr,
    code_value_conductors A π B η z hη hv ho p hp hinj hmem hirr, ?_⟩
  obtain ⟨g, w, hgN, hg, hww, hs, hr⟩ :=
    code_prime_spectral_local A π B η hη hnt z hv p hp hinj hdiv
  exact ⟨g, w, hgN, hg.trans hw.1.symm, hww.trans hg.symm, hs, hr⟩

end Feit.ConductorWidth.CodeProduct
