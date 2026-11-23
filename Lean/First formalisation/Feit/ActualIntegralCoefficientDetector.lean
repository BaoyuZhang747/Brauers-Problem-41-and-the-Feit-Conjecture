import Feit.IntegralDecompositionCovariance
import Feit.SelectedSimpleClassAction
import Feit.PrimeIntegralPermutationDetector

/-! The fixed coefficient argument for the actual integral decomposition
matrix on a stable subset of actual simple classes. Bijectivity of that
specific map is the algebraic basic-set hypothesis. Identifying it with a
basis of Brauer character functions requires the separate semantic bridge. -/

noncomputable section
namespace Feit.ActualIntegralCoefficientDetector

open SimpleRepresentationClasses IntegralDecompositionCovariance

universe u
variable {O F k G I P : Type u} [CommRing O] [IsDomain O] [Field F] [Field k]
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
    (S : Set (Class k G))
    (hS : ∀ g c, c ∈ S → automorphism (a g) c ∈ S)
    (hbij : Function.Bijective
      (selectedDecompositionMap (O := O) (k := k) V ρ (selectedClass (S := S))))
    (i : I) (hi : ∀ g : P, g • i = i) :
    ∃ c : Class k G, c ∈ S ∧ (∀ g : P, automorphism (a g) c = c) ∧
      ¬ p ∣ decompositionWeight O k (ρ i) c := by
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
  have hn : (decompositionWeight O k (ρ i) (selectedClass c) : ZMod p) ≠ 0 := by
    simpa only [coefficientMatrix, Int.cast_natCast] using hw
  exact fun hd => hn ((ZMod.natCast_eq_zero_iff _ p).mpr hd)

end Feit.ActualIntegralCoefficientDetector
