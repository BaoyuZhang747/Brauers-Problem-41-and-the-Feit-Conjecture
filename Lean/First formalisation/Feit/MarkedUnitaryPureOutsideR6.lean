import Feit.MarkedUnitaryPureFoldR6

/-! The pure-fold lower parameter is the original marked quadratic outside
label. The only change is its proved rank equality when the actual middle
rank vanishes; the same embedding, psi and own-level norm are preserved. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPureOutsideR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDualOrbitsR5 QuadraticScalarFrobeniusR6 QuadraticFiniteFieldTraceOneR2
open ActualSourceScalarLabelsR5 UnitaryPureHCLabelsR6 MarkedUnitaryPureFoldR6
open YoungDiagramRemovableDominoR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ)
  (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L (2*l))
  (hdom : RemovableDomino Lambda mu)
  (hzero : MarkedScalarLabelsR6.middleRank L (inverseFrobenius F L)
    (commonLevel (2*l)) (2*l) Lambda mu lam=0)

local instance oldFinite : Finite (fixedTorus (inverseFrobenius F L) (level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos (2*l))).to_subtype
local instance squareFinite : Finite (fixedTorus ((inverseFrobenius F L)^2) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)
local instance quadraticFinite : Finite (fixedTorus (frobenius F K L hquad e) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.quadraticFiniteTorus F K L hquad e (2*l)

theorem outsideLabel_eq_original :
    outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero =
      cast (congrArg (fun r => LowerLabel F K L hquad e r)
        (outsideRank_eq F L l Lambda mu lam hdom hzero))
        (MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi
          (2*l) Lambda mu lam hdom) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  letI : Finite (fixedTorus (scalarFrobenius K L) (level l)) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic K L _ (commonLevel_pos (2*l))).to_subtype
  let make (r : ℕ) (hr : commonLevel r ∣ level l)
      (A : ScalarLabels L ((inverseFrobenius F L)^2) (level l) r) :
      LowerLabel F K L hquad e r :=
    (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv K L r (level l)
      (commonLevel_pos (2*l)) hr).symm
      (labelsEquiv K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
        (linear_power K L) (linear_cast_zero K L) (level l) (commonLevel_pos (2*l)) r
        (transportLabels _ _ (square_eq F K L hquad e) (level l) r A))
  have natural (r s : ℕ) (he : r=s) (hr : commonLevel r ∣ level l)
      (hs : commonLevel s ∣ level l)
      (A : ScalarLabels L ((inverseFrobenius F L)^2) (level l) r) :
      make s hs (cast (congrArg (fun t => ScalarLabels L
        ((inverseFrobenius F L)^2) (level l) t) he) A)=
        cast (congrArg (fun t => LowerLabel F K L hquad e t) he) (make r hr A) := by
    subst s
    rfl
  exact natural _ l (outsideRank_eq F L l Lambda mu lam hdom hzero)
    (MarkedQuadraticOutsideLabelsR6.outsideLevel_dvd F L (2*l) Lambda mu hdom lam)
    (Nat.factorial_dvd_factorial (by omega))
    (MarkedSquaredScalarLabelsR6.outsideLabels L (inverseFrobenius F L)
      (level l) (2*l) Lambda lam)

end Feit.MarkedUnitaryPureOutsideR6
