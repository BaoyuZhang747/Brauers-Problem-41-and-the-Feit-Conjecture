import Feit.IntegralDecompositionExtensionCovariance
import Feit.SelectedSimpleClassAction
import Feit.PrimeIntegralPermutationDetector

/-! The fixed coefficient argument for the actual integral decomposition
matrix after genuine residue extension k→E on a stable subset of actual simple classes. Bijectivity of that
specific map is the algebraic basic-set hypothesis. The field E may be
the algebraic closure of k; the DVR hypothesis remains on its actual residue k. Identifying it with a
basis of Brauer character functions requires the separate semantic bridge. -/

noncomputable section
namespace Feit.ActualIntegralExtensionDetector

open SimpleRepresentationClasses IntegralDecompositionExtensionCovariance

universe u
variable {O F k E G I P : Type u} [CommRing O] [IsDomain O] [Field F] [Field k] [Field E] [Algebra k E]
  [Algebra O F] [Algebra O k] [Group G] [Finite G]
  [Fintype I] [DecidableEq I] [Group P] [MulAction P I]
  (V : I → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module O (V i)]
  [∀ i, Module F (V i)] [∀ i, IsScalarTower O F (V i)]
  [∀ i, FiniteDimensional F (V i)]
  (ρ : ∀ i, Representation F G (V i)) (a : P →* MulAut G)

theorem exists_fixed_decomposition_coefficient {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P)
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (e : ∀ g i, Representation.Equiv (pull (a g) (ρ i)) (ρ (g • i)))
    (S : Set (Class E G))
    (hS : ∀ g c, c ∈ S → automorphism (a g) c ∈ S)
    (hbij : Function.Bijective
      (selectedDecompositionMap (O := O) (k := k) V ρ (selectedClass (S := S))))
    (i : I) (hi : ∀ g : P, g • i = i) :
    ∃ c : Class E G, c ∈ S ∧ (∀ g : P, automorphism (a g) c = c) ∧
      ¬ p ∣ decompositionWeightAfterExtension O k E (ρ i) c := by
  letI := selectedClassAction a S hS
  let T := LinearEquiv.ofBijective
    (selectedDecompositionMap (O := O) (k := k) V ρ (selectedClass (S := S))) hbij
  have hT : ∀ (g : P) f, T (IntegralBasicSetDetector.permute g f) =
      IntegralBasicSetDetector.permute g (T f) := by
    intro g f
    exact selectedDecompositionMap_equivariant V ρ a system h e
      (selectedClass (S := S)) (selectedClass_smul a S hS) g f
  obtain ⟨c, hc, hw⟩ := PrimeIntegralPermutationDetector.exists_fixed_basis_coefficient
    hP T hT i hi
  refine ⟨selectedClass c, c.down.property,
    fun g => congrArg selectedClass (hc g), ?_⟩
  change (((selectedDecompositionMap (O := O) (k := k) V ρ
    (selectedClass (S := S)) (Pi.single i (1 : ℤ)) c : ℤ) : ZMod p)) ≠ 0 at hw
  rw [selectedDecompositionMap_single] at hw
  have hn : (decompositionWeightAfterExtension O k E (ρ i) (selectedClass c) : ZMod p) ≠ 0 := by
    simpa only [coefficientMatrix, Int.cast_natCast] using hw
  exact fun hd => hn ((ZMod.natCast_eq_zero_iff _ p).mpr hd)

end Feit.ActualIntegralExtensionDetector
