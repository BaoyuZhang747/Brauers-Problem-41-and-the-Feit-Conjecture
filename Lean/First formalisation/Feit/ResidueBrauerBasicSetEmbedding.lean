import Feit.ResidueBrauerBasicSet
import Feit.IntegralFunctionBasisEmbedding

/-! The function basic-set property is unchanged when the actual coefficient
field is embedded into the complex numbers (or another field). The ordinary
functions may be identified with prescribed characters by their actual
affording equality; no additional independence or span premise is used. -/

noncomputable section
namespace Feit.ResidueBrauerBasicSet

open SimpleRepresentationClasses IntegralFunctionBasis

universe u v
variable {p : ℕ} {O F E G I C : Type u} {K : Type v}
  [CommRing O] [Field F] [Field E] [Field K]
  [Algebra O F] [Algebra O E] [Group G] [Finite G]
  (V : I → Type u) [∀ i, AddCommGroup (V i)]
  [∀ i, Module F (V i)]
  (ρ : ∀ i, Representation F G (V i))
  (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
  (classes : C → Class E G)

/-- All values use the same injective field embedding, including the
integral lifts defining the irreducible Brauer functions. -/
theorem isIntegralBasicSet_iff_embedded (f : F →+* K) :
    IsIntegralBasicSet V ρ r classes ↔
      IsBasisOfLattice
        (fun i (g : PrimeRegularElement (G := G) p) => f ((ρ i).character g.val))
        (fun c g => f (ResidueBrauerCharacter.character (K := F) r
          (representation E G (classes c)) g)) :=
  (isBasisOfLattice_mapValues_iff f _ _).symm

/-- If the actual fraction-field representations afford the prescribed
embedded ordinary characters, the source function-basis premise transfers
exactly to the coefficient field. -/
theorem isIntegralBasicSet_iff_embedded_affords (f : F →+* K)
    (χ : I → G → K) (hχ : ∀ i g, f ((ρ i).character g) = χ i g) :
    IsIntegralBasicSet V ρ r classes ↔
      IsBasisOfLattice
        (fun i (g : PrimeRegularElement (G := G) p) => χ i g.val)
        (fun c g => f (ResidueBrauerCharacter.character (K := F) r
          (representation E G (classes c)) g)) := by
  simpa only [hχ] using isIntegralBasicSet_iff_embedded V ρ r classes f

end Feit.ResidueBrauerBasicSet

namespace Feit.ResidueBrauerCharacter

universe u
variable {p : ℕ} {O F K E G M : Type u}
  [CommRing O] [Field F] [Field K] [Field E]
  [Algebra O F] [Algebra O K] [Algebra F K] [IsScalarTower O F K]
  [Algebra O E] [Group G] [Finite G]
  [AddCommGroup M] [Module E M] [FiniteDimensional E M]

theorem character_algebraMap
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (ρ : Representation E G M) (g : PrimeRegularElement (G := G) p) :
    algebraMap F K (character (K := F) r ρ g) = character (K := K) r ρ g :=
  (IsScalarTower.algebraMap_apply O F K (integralValue r ρ g)).symm

end Feit.ResidueBrauerCharacter

namespace Feit.ResidueBrauerBasicSet

open SimpleRepresentationClasses IntegralFunctionBasis

universe u
variable {p : ℕ} {O F K E G I C : Type u}
  [CommRing O] [Field F] [Field K] [Field E]
  [Algebra O F] [Algebra O K] [Algebra F K] [IsScalarTower O F K]
  [Algebra O E] [Group G] [Finite G]
  (V : I → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  (ρ : ∀ i, Representation F G (V i))
  (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
  (classes : C → Class E G)

/-- In a commuting coefficient tower, the embedded Brauer functions are
literally the root-sum Brauer functions in the target field. -/
theorem isIntegralBasicSet_iff_scalarTower_affords
    (χ : I → G → K) (hχ : ∀ i g, algebraMap F K ((ρ i).character g) = χ i g) :
    IsIntegralBasicSet V ρ r classes ↔
      IsBasisOfLattice
        (fun i (g : PrimeRegularElement (G := G) p) => χ i g.val)
        (fun c => ResidueBrauerCharacter.character (K := K) r
          (representation E G (classes c))) := by
  simpa only [ResidueBrauerCharacter.character_algebraMap] using
    isIntegralBasicSet_iff_embedded_affords V ρ r classes (algebraMap F K) χ hχ

end Feit.ResidueBrauerBasicSet
