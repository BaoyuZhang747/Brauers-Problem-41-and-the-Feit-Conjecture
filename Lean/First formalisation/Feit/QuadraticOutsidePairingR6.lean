import Feit.QuadraticScalarFrobeniusR6
import Feit.SourceSquaredTorusPairingR6
import Feit.MarkedUnitaryLeviDeterminantR6
import Feit.ActualSourceScalarLabelsR5

/-! The determinant of the actual outside GL(K) block, its scalar embedding,
and the same-psi norm-inflated determinant line agree. Quadratic conjugation
is the actual q-power map, so the paired determinant is a/sigma(a), not an
independently chosen scalar map. No Harish--Chandra identity is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticOutsidePairingR6
open FiniteTorusCharacterFourierR3 SourceScalarDeterminantBridgeR5
open SourceSquaredTorusPairingR6 QuadraticScalarFrobeniusR6
open FiniteUnitaryEigenKernelProfilesR3 FiniteMatrixPrimaryOrbitsR3
open ActualSourceScalarLabelsR5 QuadraticFiniteFieldTraceOneR2
open MarkedUnitaryLeviDeterminantR6

section Transport
variable {L : Type*} [Field L] (φ θ : MulAut Lˣ) (h : φ=θ)

def torusCast (d : ℕ) : fixedTorus φ d ≃* fixedTorus θ d := by
  subst θ
  exact MulEquiv.refl _

@[simp] theorem torusCast_val (d : ℕ) (x : fixedTorus φ d) :
    (torusCast φ θ h d x).val=x.val := by
  subst θ
  rfl

theorem pairing_cast (F : Type*) [Field F] [Finite F] [Algebra F L]
    [Algebra.IsAlgebraic F L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (ψ : SourceFiniteFieldConventionR5.Convention L p)
    (Q P : ℤ) (hQP : Q=P) (hφ : ∀x,φ x=x^Q) (hθ : ∀x,θ x=x^P)
    (hQ : (Q:L)=0) (hP : (P:L)=0) (d : ℕ) (hd : 0<d)
    (a x : fixedTorus φ d) :
    dualCharacter F L p ψ θ P hθ hP d hd (torusCast φ θ h d a)
      (torusCast φ θ h d x)=dualCharacter F L p ψ φ Q hφ hQ d hd a x := by
  subst θ
  subst P
  rfl
end Transport

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def embeddedUnit : Kˣ →* Lˣ := Units.map e.toMonoidHom

@[simp] theorem embeddedUnit_val (a : Kˣ) :
    (embeddedUnit F K L e a:L)=e (a:K) := rfl

def embeddedSquare (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) :
    Kˣ →* fixedTorus ((inverseFrobenius F L)^2) 1 :=
  (embeddedUnit F K L e).codRestrict _ (fun a => by
    change (((inverseFrobenius F L)^2:MulAut Lˣ):Lˣ→Lˣ)^[1]
      (embeddedUnit F K L e a)=_
    rw [Function.iterate_one,pow_two,MulAut.mul_apply,
      FiniteScalarFrobeniusOrbitsR3.unitary_square]
    apply Units.ext
    change (e (a:K))^(Nat.card F*Nat.card F)=e (a:K)
    rw [← map_pow,← pow_two,pow_card_sq F K hquad])

@[simp] theorem embeddedSquare_val (a : Kˣ) :
    (embeddedSquare F K L hquad e a).val=embeddedUnit F K L e a := rfl

theorem squareNorm_embedded (a : Kˣ) :
    (squareNorm (inverseFrobenius F L) (embeddedSquare F K L hquad e a)).val=
      embeddedUnit F K L e (a / sigmaUnits F K hquad a) := by
  rw [squareNorm_val]
  apply Units.ext
  simp only [Units.val_mul,inverseFrobenius_val,embeddedSquare_val,embeddedUnit_val,
    Units.val_div_eq_div_val,sigmaUnits_val]
  rw [map_div₀,sigma_apply,map_pow,div_eq_mul_inv]

theorem pairedLevi_norm (l v : ℕ) (A : (Matrix (Fin l) (Fin l) K)ˣ) :
    embeddedUnit F K L e (Matrix.GeneralLinearGroup.det
      (MarkedUnitaryLeviFactorsR6.inverseHom F K hquad l v (A,1)).val)=
    (squareNorm (inverseFrobenius F L)
      (embeddedSquare F K L hquad e (Matrix.GeneralLinearGroup.det A))).val := by
  rw [MarkedUnitaryLeviDeterminantR6.inverseHom_det]
  simp only [OneMemClass.coe_one,map_one,mul_one]
  exact (squareNorm_embedded F K L hquad e _).symm

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

theorem outside_pairing_norm (c : fixedTorus (inverseFrobenius F L) 1) (a : Kˣ) :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    dualCharacter K L p ψ (scalarFrobenius K L) (Nat.card K:ℤ)
      (linear_power K L) (linear_cast_zero K L) 1 Nat.one_pos
      (torusCast _ _ (square_eq F K L hquad e) 1 (fixedInSquare (inverseFrobenius F L) c))
      (torusCast _ _ (square_eq F K L hquad e) 1 (embeddedSquare F K L hquad e a))=
    dualCharacter F L p ψ (inverseFrobenius F L) (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) 1 Nat.one_pos c
      (squareNorm (inverseFrobenius F L) (embeddedSquare F K L hquad e a)) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  have hQ : (-(Nat.card F:ℤ))^2=(Nat.card K:ℤ) := by
    rw [card_eq F K hquad]
    push_cast
    ring
  refine (pairing_cast ((inverseFrobenius F L)^2) (scalarFrobenius K L)
    (square_eq F K L hquad e) K p ψ
    ((-(Nat.card F:ℤ))^2) (Nat.card K:ℤ) hQ
    (square_power L _ _ (unitary_power F L)) (linear_power K L)
    (square_cast_zero L _ (unitary_cast_zero F L)) (linear_cast_zero K L)
    1 Nat.one_pos (fixedInSquare (inverseFrobenius F L) c)
    (embeddedSquare F K L hquad e a)).trans ?_
  rw [← dualCharacter_baseField F L p ψ _ _
    (square_power L _ _ (unitary_power F L))
    (square_cast_zero L _ (unitary_cast_zero F L)) K 1 Nat.one_pos]
  exact DFunLike.congr_fun (degree_one_pairing_norm F L p ψ _ _
    (unitary_power F L) (unitary_cast_zero F L) c) (embeddedSquare F K L hquad e a)

end Feit.QuadraticOutsidePairingR6
