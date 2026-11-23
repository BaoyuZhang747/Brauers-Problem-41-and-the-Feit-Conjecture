import Feit.E8OriginalAlgebraicTorusKernelR57
import Feit.E8A4OriginalRootTransportR50
import Feit.TypeA4PairKernelRootsR20

/-! The SAME algebraic torus point annihilates exactly the two literal A4
root sets in the GIVEN original root system. The original basis/reflection
and reverse-word coverage inputs are precisely those of retained R50;
the norm criterion, point kernel and two-factor classification are reused.
No second root system or torus point is selected. The actual restricted
root/coroot interpretation in H remains a separate source application. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalAlgebraicRootPairR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21

/-- Exact original annihilated roots, derived from the retained original
simple-root dictionary and the natural evaluation of the GIVEN sD. -/
theorem original_algebraic_root_pair
    (K : Type) [Field K]
    (D : Grp (Over (Spec (CommRingCat.of K))))
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair, x ∈ L ↔
      ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    (basis : glued ≃+ L) (reflection : Fin 8 → Equiv.Perm L)
    (hreflection : ∀ i x, basis (simpleReflection i x) = reflection i (basis x))
    (roots : Set L) (hbase : ∀ i, basis (basisRoot i).val ∈ roots)
    (hstable : ∀ i x, x ∈ roots → reflection i x ∈ roots)
    (hcoverage : ∀ x ∈ roots, ∃ w : List (Fin 8), ∃ i : Fin 8,
      x = E8A4OriginalRootTransportR50.originalWord reflection w (basis (basisRoot i).val))
    (hnorm : ∀ x : glued, pairForm (basis x).val (basis x).val = pairForm x.val x.val)
    (sD : base K ⟶ D.X) (horder : orderOf sD = 5)
    (hrootKernel : rootPair.comap L.subtype ≤
      ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker)
    (x : L) :
    (x ∈ roots ∧ ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd x).toMul = 1) ↔
      (∃ i j : Fin 5, i ≠ j ∧ x.val = (TypeADiagonalLatticesR8.root (Fin 5) i j, 0)) ∨
        (∃ i j : Fin 5, i ≠ j ∧ x.val = (0, TypeADiagonalLatticesR8.root (Fin 5) i j)) := by
  have hk := E8OriginalAlgebraicTorusKernelR57.original_algebraic_point_kernel
    K D L coordinates hroot hself sD horder hrootKernel
  have hr := E8A4OriginalRootTransportR50.original_norm_two_iff
    basis reflection hreflection roots hbase hstable hcoverage
      (fun y : L => pairForm y.val y.val) hnorm x
  change (x ∈ roots ∧ x ∈ ((coordinates.evaluation (CommAlgCat.of K K)
    ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker) ↔ _
  rw [hk]
  change (x ∈ roots ∧ x.val ∈ rootPair) ↔ _
  rw [hr]
  exact and_comm.trans (TypeA4PairKernelRootsR20.rootPair_norm_two_iff x.val)

end Feit.E8OriginalAlgebraicRootPairR57
