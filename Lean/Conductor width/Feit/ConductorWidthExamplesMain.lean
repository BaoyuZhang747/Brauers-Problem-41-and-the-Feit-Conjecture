import Feit.ConductorWidthExamplesCode
import Feit.ConductorWidthMain

/-! The manuscript's numerical examples instantiated on actual finite
product-code groups and actual irreducible characters. The unitary input
is supplied by the unconditional main theorem, including q=3. -/

noncomputable section
open scoped BigOperators
namespace Feit.ConductorWidth.Examples
open ConductorWidthUnitary CodeProduct

local instance examplesThreePrimes (i : Fin 3) : Fact (primes3 i).Prime := ⟨primes3_prime i⟩
local instance examplesSevenPrimes (i : Fin 7) : Fact (primes7 i).Prime := ⟨primes7_prime i⟩

abbrev ThreeGroup := codeSubgroup (fun i => Outer (primes3 i)) (fun i => parity (primes3 i)) threeCode
abbrev SevenGroup := codeSubgroup (fun i => Outer (primes7 i)) (fun i => parity (primes7 i)) sevenCode

def threeCharacter : OrdinaryIrreducibleCharacter ThreeGroup :=
  primitiveCodeCharacter primes3 primes3_admissible threeCode

def sevenCharacter : OrdinaryIrreducibleCharacter SevenGroup :=
  primitiveCodeCharacter primes7 primes7_admissible sevenCode

theorem three_character_properties :
    threeCharacter.IsPrimitive ∧ Function.Injective threeCharacter.representation ∧
    characterConductor threeCharacter.character = 1407 ∧
    width threeCharacter.character = 2 ∧ cyclicWidth threeCharacter.character = 2 ∧
    fieldWidth threeCharacter.character = 2 ∧
    Feit.ConductorWidthTrace.galoisGeneratorNumber threeCharacter = 2 ∧
    Set.range (fun g : ThreeGroup => conductor (valueField threeCharacter.character g)) =
      {1, 21, 201, 469} := by
  obtain ⟨hprim, hfaith, hc, hw, hcw, hfw, hgn, hvalues, _⟩ :=
    primitive_code_construction primes3 primes3_admissible primes3_injective
      threeCode threeCode_fullSupport
  refine ⟨hprim, hfaith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.trans primes3_product
  · exact hw.trans threeCode_width
  · exact hcw.trans threeCode_width
  · exact hfw.trans threeCode_finrank
  · exact hgn.trans threeCode_finrank
  · exact hvalues.trans three_support_range

theorem seven_character_properties :
    sevenCharacter.IsPrimitive ∧ Function.Injective sevenCharacter.representation ∧
    characterConductor sevenCharacter.character = 2815172031 ∧
    width sevenCharacter.character = 3 ∧ cyclicWidth sevenCharacter.character = 3 ∧
    fieldWidth sevenCharacter.character = 3 ∧
    Feit.ConductorWidthTrace.galoisGeneratorNumber sevenCharacter = 3 ∧
    Set.range (fun g : SevenGroup => conductor (valueField sevenCharacter.character g)) =
      Set.range (fun b : sevenCode => Code.supportProduct primes7 b.val) := by
  obtain ⟨hprim, hfaith, hc, hw, hcw, hfw, hgn, hvalues, _⟩ :=
    primitive_code_construction primes7 primes7_admissible primes7_injective
      sevenCode sevenCode_fullSupport
  refine ⟨hprim, hfaith, ?_, ?_, ?_, ?_, ?_, hvalues⟩
  · refine hc.trans ?_
    norm_num [primes7, Fin.prod_univ_succ]
  · exact hw.trans sevenCode_width
  · exact hcw.trans sevenCode_width
  · exact hfw.trans sevenCode_finrank
  · exact hgn.trans sevenCode_finrank

theorem seven_dependent_support (x y : Fin 3 → Code.F₂)
    (h : x = 0 ∨ y = 0 ∨ x = y) :
    ((Finset.univ : Finset (Fin 7)).filter (fun i => encode3 x i ≠ 0 ∨ encode3 y i ≠ 0)).card ≤ 4 := by
  decide +revert
end Feit.ConductorWidth.Examples

