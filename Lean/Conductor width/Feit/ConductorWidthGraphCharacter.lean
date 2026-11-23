import Feit.ConductorWidthGraphNumbered
import Feit.ConductorWidthMain

/-! The graph cut-space paragraph for actual finite groups and actual
ordinary irreducible characters. Its local unitary characters, their
Galois laws and all cut-code identities are proved in the imported
development; none is an external character-existence hypothesis. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Graph
open CodeProduct ConductorWidthUnitary

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
local instance graphCharacterEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

theorem graph_character_construction (hc : G.Connected)
    (p : Fin (Fintype.card G.edgeSet) → ℕ) [∀ i, Fact (p i).Prime]
    (hp : ∀ i, Admissible (p i)) (hinj : Function.Injective p) :
    let χ := primitiveCodeCharacter p hp (numberedCutCode G)
    χ.IsPrimitive ∧ Function.Injective χ.representation ∧
    characterConductor χ.character = ∏ i, p i ∧
    width χ.character = Nat.clog 2 G.chromaticNumber.toNat ∧
    cyclicWidth χ.character = Nat.clog 2 G.chromaticNumber.toNat ∧
    fieldWidth χ.character = Fintype.card V - 1 ∧
    Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Fintype.card V - 1 := by
  obtain ⟨hprim, hfaith, hcond, hw, hcyc, hfield, hgen, _⟩ :=
    primitive_code_construction p hp hinj (numberedCutCode G)
      (numberedCutCode_fullSupport G)
  refine ⟨hprim, hfaith, hcond, ?_, ?_, ?_, ?_⟩
  · simpa only [numberedCutCode_coveringDimension] using hw
  · simpa only [numberedCutCode_coveringDimension] using hcyc
  · simpa only [numberedCutCode_finrank G hc] using hfield
  · simpa only [numberedCutCode_finrank G hc] using hgen

/-- The manuscript's graph example, with the finite group and its
primitive faithful character constructed rather than supplied. -/
theorem exists_graph_character (hc : G.Connected) :
    ∃ (H : Type) (hH : Group H), letI := hH
      ∃ (fH : Finite H), letI := fH
      ∃ χ : OrdinaryIrreducibleCharacter H,
        χ.IsPrimitive ∧ Function.Injective χ.representation ∧
        width χ.character = Nat.clog 2 G.chromaticNumber.toNat ∧
        cyclicWidth χ.character = Nat.clog 2 G.chromaticNumber.toNat ∧
        fieldWidth χ.character = Fintype.card V - 1 ∧
        Feit.ConductorWidthTrace.galoisGeneratorNumber χ = Fintype.card V - 1 := by
  obtain ⟨p, hinj, hprime⟩ :=
    exists_distinct_primes_seven_mod_twelve (Fintype.card G.edgeSet)
  letI : ∀ i, Fact (p i).Prime := fun i => ⟨(hprime i).1⟩
  obtain ⟨hprim, hfaith, _, hw, hcyc, hfield, hgen⟩ :=
    graph_character_construction G hc p (fun i => Or.inr (hprime i).2) hinj
  exact ⟨codeSubgroup (fun i => Outer (p i)) (fun i => parity (p i)) (numberedCutCode G),
    inferInstance, inferInstance,
    primitiveCodeCharacter p (fun i => Or.inr (hprime i).2) (numberedCutCode G),
    hprim, hfaith, hw, hcyc, hfield, hgen⟩

end Feit.ConductorWidth.Graph
