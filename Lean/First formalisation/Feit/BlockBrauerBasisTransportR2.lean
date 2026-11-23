import Feit.ModularBlockUnion
import Feit.IntegralFunctionBasis

/-! Transporting one literal block-union basic set between two compatible
coefficient diagrams in the same modular field. Equality of the actual Brauer
characters identifies the ranges of the actual block-union function families.
No basis condition in all diagrams is postulated. -/

noncomputable section
namespace Feit.ModularBlocks

open SimpleRepresentationClasses ResidueBrauerCharacter IntegralFunctionBasis

universe u v
variable {p : ℕ} {O₁ O₂ E K G : Type u}
  [CommRing O₁] [CommRing O₂] [Field E] [Field K]
  [Algebra O₁ E] [Algebra O₂ E] [Algebra O₁ K] [Algebra O₂ K]
  [IsAlgClosed E] [CharP E p] [CharZero K] [Group G] [Finite G]
  (hp : p.Prime)
  (r₁ : CompatibleResidueRootLift O₁ E (primeRegularExponent p G))
  (r₂ : CompatibleResidueRootLift O₂ E (primeRegularExponent p G))
  (U : Set (Block E G))

theorem brauerFunctions_range_eq_of_character_eq
    (hchar : ∀ c : Class E G,
      character (K := K) r₁ (representation E G c) =
        character (K := K) r₂ (representation E G c)) :
    Set.range (fun χ : brauerFunctions (K := K) hp r₁ U => χ.val.val) =
      Set.range (fun χ : brauerFunctions (K := K) hp r₂ U => χ.val.val) := by
  ext f
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨c, hc, hχ⟩ := χ.property
    refine ⟨⟨ofClass hp r₂ c, ⟨c, hc, rfl⟩⟩, ?_⟩
    exact (hchar c).symm.trans (congrArg Subtype.val hχ)
  · rintro ⟨χ, rfl⟩
    obtain ⟨c, hc, hχ⟩ := χ.property
    refine ⟨⟨ofClass hp r₁ c, ⟨c, hc, rfl⟩⟩, ?_⟩
    exact (hchar c).trans (congrArg Subtype.val hχ)

theorem block_basicSet_iff_of_character_eq {I : Type v}
    (a : I → PrimeRegularElement (G := G) p → K)
    (hchar : ∀ c : Class E G,
      character (K := K) r₁ (representation E G c) =
        character (K := K) r₂ (representation E G c)) :
    IsBasisOfLattice a (fun χ : brauerFunctions (K := K) hp r₁ U => χ.val.val) ↔
      IsBasisOfLattice a (fun χ : brauerFunctions (K := K) hp r₂ U => χ.val.val) := by
  unfold IsBasisOfLattice
  rw [brauerFunctions_range_eq_of_character_eq hp r₁ r₂ U hchar]

end Feit.ModularBlocks
