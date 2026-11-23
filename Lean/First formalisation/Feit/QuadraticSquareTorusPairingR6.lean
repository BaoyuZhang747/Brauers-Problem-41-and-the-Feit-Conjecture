import Feit.QuadraticOutsidePairingR6

/-! At every positive period, the quadratic-field linear pairing and the
original unitary pairing on the doubled-period torus use exactly the same
source psi. The actual torus equivalence preserves its underlying units.
This is a proved normalization join, independent of any HC statement. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticSquareTorusPairingR6
open FiniteTorusCharacterFourierR3 SourceScalarDeterminantBridgeR5
open SourceSquaredTorusPairingR6 QuadraticScalarFrobeniusR6
open FiniteUnitaryEigenKernelProfilesR3 FiniteMatrixPrimaryOrbitsR3
open ActualSourceScalarLabelsR5 QuadraticFiniteFieldTraceOneR2 QuadraticOutsidePairingR6

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def quadraticEquiv (d : ℕ) :
    fixedTorus (frobenius F K L hquad e) d ≃* fixedTorus (inverseFrobenius F L) (2*d) :=
  (torusCast _ _ (square_eq F K L hquad e) d).symm.trans
    (squareEquiv (inverseFrobenius F L) d)

theorem quadraticEquiv_val (d : ℕ) (x : fixedTorus (frobenius F K L hquad e) d) :
    (quadraticEquiv F K L hquad e d x).val=x.val := by
  change ((torusCast _ _ (square_eq F K L hquad e) d).symm x).val=x.val
  have hh := torusCast_val _ _ (square_eq F K L hquad e) d
    ((torusCast _ _ (square_eq F K L hquad e) d).symm x)
  simpa only [MulEquiv.apply_symm_apply] using hh.symm

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem square_pairing (d : ℕ) (hd : 0<d)
    (a x : fixedTorus ((inverseFrobenius F L)^2) d) :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    dualCharacter K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
      (linear_power K L) (linear_cast_zero K L) d hd
      (torusCast _ _ (square_eq F K L hquad e) d a)
      (torusCast _ _ (square_eq F K L hquad e) d x)=
    dualCharacter F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (2*d) (by omega)
      (squareEquiv (inverseFrobenius F L) d a)
      (squareEquiv (inverseFrobenius F L) d x) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  have hQ : (-(Nat.card F:ℤ))^2=(Nat.card K:ℤ) := by
    rw [card_eq F K hquad]
    push_cast
    ring
  refine (pairing_cast ((inverseFrobenius F L)^2) (scalarFrobenius K L)
    (square_eq F K L hquad e) K p psi ((-(Nat.card F:ℤ))^2) (Nat.card K:ℤ) hQ
    (square_power L _ _ (unitary_power F L)) (linear_power K L)
    (square_cast_zero L _ (unitary_cast_zero F L)) (linear_cast_zero K L) d hd a x).trans ?_
  rw [← dualCharacter_baseField F L p psi _ _
    (square_power L _ _ (unitary_power F L))
    (square_cast_zero L _ (unitary_cast_zero F L)) K d hd]
  exact (DFunLike.congr_fun (dualCharacter_square F L p psi _ _
    (unitary_power F L) (unitary_cast_zero F L) d hd a) x).symm

theorem quadraticEquiv_pairing (d : ℕ) (hd : 0<d)
    (a x : fixedTorus (frobenius F K L hquad e) d) :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    dualCharacter K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
      (linear_power K L) (linear_cast_zero K L) d hd a x=
    dualCharacter F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (2*d) (by omega)
      (quadraticEquiv F K L hquad e d a) (quadraticEquiv F K L hquad e d x) := by
  obtain ⟨b,rfl⟩ := (torusCast _ _ (square_eq F K L hquad e) d).surjective a
  obtain ⟨y,rfl⟩ := (torusCast _ _ (square_eq F K L hquad e) d).surjective x
  simpa only [quadraticEquiv,MulEquiv.trans_apply,MulEquiv.symm_apply_apply] using
    square_pairing F K L hquad e p psi d hd b y

end Feit.QuadraticSquareTorusPairingR6
