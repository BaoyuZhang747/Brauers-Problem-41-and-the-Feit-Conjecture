import Feit.BrauerFunctionSelectedClasses
import Feit.ResidueBrauerBasicSetEmbedding

/-! One source-semantic adapter for the detector: a stable selected set of
actual embedded Brauer functions and an ordinary function basic set yield
the actual coefficient-field basic-set premise and the stable simple-class
subset. Every function uses the same compatible residue-root inverse. -/

noncomputable section
namespace Feit.ResidueBrauerBasicSet

open SimpleRepresentationClasses IntegralFunctionBasis ResidueBrauerCharacter

universe u v
variable {p : ℕ} {O F K E G I : Type u}
  [CommRing O] [Field F] [Field K] [Field E] [CharZero K]
  [Algebra O F] [Algebra O K] [Algebra F K] [IsScalarTower O F K]
  [Algebra O E] [Group G] [Finite G] [IsAlgClosed E] [CharP E p]
  (V : I → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  (ρ : ∀ i, Representation F G (V i))
  (hp : p.Prime) (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
  (S : Set (IrreducibleBrauerFunction (K := K) hp r))
  (χ : I → G → K) (hχ : ∀ i g, algebraMap F K ((ρ i).character g) = χ i g)

include hχ in
/-- A literal source basis of the selected embedded Brauer functions gives
the exact F-valued basic-set premise used by the actual JH coefficient map.
The case K = complex numbers uses the actual common-field affording map. -/
theorem basicSet_of_source_functions
    (hbase : IsBasisOfLattice
      (fun i (g : PrimeRegularElement (G := G) p) => χ i g.val)
      (fun φ : S => φ.val.val)) :
    IsIntegralBasicSet V ρ r (selectedClass (S := classesOf hp r S)) := by
  apply (isIntegralBasicSet_iff_scalarTower_affords V ρ r
    (selectedClass (S := classesOf hp r S)) χ hχ).mpr
  exact (basicSet_iff_selected_classes hp r S _).mp hbase

include hχ in
/-- Both inputs to the class-coordinate detector come directly from source
functions: the integer basis and stability under literal inverse pullback. -/
theorem basicSet_and_stable_of_source_functions
    {P : Type v} [Group P] (a : P →* MulAut G)
    (hS : ∀ g : P, ∀ φ ∈ S, (a g) • φ ∈ S)
    (hbase : IsBasisOfLattice
      (fun i (g : PrimeRegularElement (G := G) p) => χ i g.val)
      (fun φ : S => φ.val.val)) :
    IsIntegralBasicSet V ρ r (selectedClass (S := classesOf hp r S)) ∧
      ∀ g : P, ∀ c ∈ classesOf hp r S,
        automorphism (a g) c ∈ classesOf hp r S :=
  ⟨basicSet_of_source_functions V ρ hp r S χ hχ hbase,
    classesOf_stable hp r a S hS⟩

end Feit.ResidueBrauerBasicSet
