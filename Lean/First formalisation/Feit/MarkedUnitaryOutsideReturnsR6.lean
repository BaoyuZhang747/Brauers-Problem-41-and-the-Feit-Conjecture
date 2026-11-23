import Feit.MarkedUnitaryLeviLinesR6
import Feit.MarkedQuadraticOutsideLabelsR6
import Feit.SourceLinearCommonLevelReturnsR6
import Feit.SourceScalarClosurePointsR6

/-! The original marked GU outside factor has the exact same-psi return
condition as the original marked scalar function. The actual GL(K) line
is obtained from a/sigma(a), and the full point functions identify the
squared-Frobenius label with the original one. No return premise is used. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryOutsideReturnsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5
open QuadraticScalarFrobeniusR6 QuadraticOutsidePairingR6
open QuadraticFiniteFieldTraceOneR2 MarkedQuadraticOutsideLabelsR6
open MarkedUnitaryLeviLinesR6 SourceScalarCyclotomicLabelsR6 SourceScalarLabelActionR5

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def outsideScalar (c : fixedTorus (inverseFrobenius F L) 1) :
    fixedTorus (frobenius F K L hquad e) 1 :=
  torusCast _ _ (square_eq F K L hquad e) 1
    (SourceSquaredTorusPairingR6.fixedInSquare (inverseFrobenius F L) c)

@[simp] theorem outsideScalar_val (c : fixedTorus (inverseFrobenius F L) 1) :
    (outsideScalar F K L hquad e c).val=c.val := by
  rw [outsideScalar,torusCast_val,SourceSquaredTorusPairingR6.fixedInSquare_val]

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem outsideEll_pairing (c : fixedTorus (inverseFrobenius F L) 1) :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    outsideEll F K L hquad e (unitaryPairing F L p psi 1 Nat.one_pos c) =
      linearPairing K L p psi 1 Nat.one_pos (outsideScalar F K L hquad e c) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  apply MonoidHom.ext
  intro z
  obtain ⟨a,rfl⟩ := (DeterminantScalarTorusR5.linearUnitsEquiv K L).surjective z
  change unitaryPairing F L p psi 1 Nat.one_pos c
    (SourceSquaredTorusPairingR6.squareNorm (inverseFrobenius F L)
      (embeddedSquare F K L hquad e
        ((DeterminantScalarTorusR5.linearUnitsEquiv K L).symm
          (DeterminantScalarTorusR5.linearUnitsEquiv K L a)))) = _
  rw [MulEquiv.symm_apply_apply]
  have he : torusCast _ _ (square_eq F K L hquad e) 1
      (embeddedSquare F K L hquad e a) = DeterminantScalarTorusR5.linearUnitsEquiv K L a := by
    apply Subtype.ext
    rw [torusCast_val]
    rfl
  simpa only [he,linearPairing,unitaryPairing,outsideScalar] using
    (outside_pairing_norm F K L hquad e p psi c a).symm

variable (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => MarkedScalarLabelsR6.outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "oldOutside" => MarkedScalarLabelsR6.outsideLabels L (inverseFrobenius F L) (commonLevel n) n Lambda lam

theorem outside_return_iff (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    FiniteTorusCyclotomicLabelsR6.linearLabels K L l sigma
        (outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom) =
      FiniteTorusDeterminantLabelsR5.linearLabels K L l
        (outsideEll F K L hquad e (unitaryPairing F L p psi 1 Nat.one_pos c))
        (outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom) ↔
    scalarLabelPower F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
        (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) l sigma oldOutside =
      scalarLabelAction F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
        (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) l c oldOutside := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  rw [outsideEll_pairing F K L hquad e p psi c]
  change FiniteTorusCyclotomicLabelsR6.linearLabels K L l sigma
      (SourceLinearCommonLevelReturnsR6.ownLevel K L p psi n l
        (MarkedScalarLabelsR6.outsideRank_le L _ _ _ Lambda mu lam hdom)
        (outsideAt F K L hquad e n Lambda lam)) =
    FiniteTorusDeterminantLabelsR5.linearLabels K L l (linearPairing K L p psi 1 Nat.one_pos (outsideScalar F K L hquad e c))
      (SourceLinearCommonLevelReturnsR6.ownLevel K L p psi n l
        (MarkedScalarLabelsR6.outsideRank_le L _ _ _ Lambda mu lam hdom)
        (outsideAt F K L hquad e n Lambda lam)) ↔ _
  rw [SourceLinearCommonLevelReturnsR6.ownLevel_return_iff]
  exact (SourceScalarClosurePointsR6.return_iff_of_points F L p psi (inverseFrobenius F L)
    (-(Nat.card F:ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (commonLevel n) (commonLevel_pos n) l K (scalarFrobenius K L) (Nat.card K:ℤ)
    (linear_power K L) (linear_cast_zero K L) (commonLevel n) (commonLevel_pos n) l
    oldOutside (outsideAt F K L hquad e n Lambda lam)
    (outsideAt_points F K L hquad e n Lambda lam).symm sigma c
    (outsideScalar F K L hquad e c) (outsideScalar_val F K L hquad e c).symm).symm

theorem outside_selftwist_iff (c : fixedTorus (inverseFrobenius F L) 1) :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    FiniteTorusDeterminantLabelsR5.linearLabels K L l
        (outsideEll F K L hquad e (unitaryPairing F L p psi 1 Nat.one_pos c))
        (outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom) =
      outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom ↔
    scalarLabelAction F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
        (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) l c oldOutside = oldOutside := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  rw [outsideEll_pairing F K L hquad e p psi c]
  change FiniteTorusDeterminantLabelsR5.linearLabels K L l (linearPairing K L p psi 1 Nat.one_pos (outsideScalar F K L hquad e c))
      (SourceLinearCommonLevelReturnsR6.ownLevel K L p psi n l
        (MarkedScalarLabelsR6.outsideRank_le L _ _ _ Lambda mu lam hdom)
        (outsideAt F K L hquad e n Lambda lam)) =
      SourceLinearCommonLevelReturnsR6.ownLevel K L p psi n l
        (MarkedScalarLabelsR6.outsideRank_le L _ _ _ Lambda mu lam hdom)
        (outsideAt F K L hquad e n Lambda lam) ↔ _
  rw [SourceLinearCommonLevelReturnsR6.ownLevel_selftwist_iff]
  exact (SourceScalarClosurePointsR6.selftwist_iff_of_points F L p psi (inverseFrobenius F L)
    (-(Nat.card F:ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (commonLevel n) (commonLevel_pos n) l K (scalarFrobenius K L) (Nat.card K:ℤ)
    (linear_power K L) (linear_cast_zero K L) (commonLevel n) (commonLevel_pos n) l
    oldOutside (outsideAt F K L hquad e n Lambda lam)
    (outsideAt_points F K L hquad e n Lambda lam).symm c
    (outsideScalar F K L hquad e c) (outsideScalar_val F K L hquad e c).symm).symm

end Feit.MarkedUnitaryOutsideReturnsR6
