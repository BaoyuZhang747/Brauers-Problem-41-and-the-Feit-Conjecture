import Feit.TypeAProductCyclicLatticeR9

/-! Coordinate zero of the actual native product source point equals the
actual single-factor projective point of its literal total-pullback class.
The SAME psi is retained. The cycle period is derived; the separate actual
return scalar period and its denominator remain explicit hypotheses. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductCyclicPointsR9
open TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8
open TypeAProductCyclicLatticeR9 TypeAProductLatticePointsR9
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : ℕ→Equiv.Perm I) (r : ℕ)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
local notation "J" => Fin (r+1)
local notation "v" => TypeAProjectiveDualWordR9.successor r
local notation "es" => (fun j : Fin (r+1)=>e (Fin.val j))
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "m" => orderOf (TypeAProductPeriodR9.coordinatePermutation J I v es)
local notation "f" => nativeEnd I e q r
local notation "B" => returnEnd I e q r
local notation "G" => dualReturn I e q r
variable (n : ℕ) (d : ℤ) (hd : (d : ℚ)≠1)
  (hreturn : TypeAProductCyclicLatticeR9.returnEnd I e
    (SignedPrimeTorusDenominatorR8.signedPrimePower p k b) r ^ n =
      d • (1 : AddMonoid.End (Character I)))
variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)
  (hcop : (d-1).natAbs.Coprime p)

def returnValue (n : ℕ) (d : ℤ) (hd : (d : ℚ)≠1)
    (hreturn : B^n=d • (1 : AddMonoid.End (Character I)))
    (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)
    (hcop : (d-1).natAbs.Coprime p) : (Character I ⧸ (B-1).range) →+ Cocharacter I →+ Additive Lˣ :=
  RationalLatticeSourcePointsR8.points (Character I) (Cocharacter I) (pairing I)
    B G n d hd hreturn (return_adjoint I e q r) L p psi hcop

def returnPoint (n : ℕ) (d : ℤ) (hd : (d : ℚ)≠1)
    (hreturn : B^n=d • (1 : AddMonoid.End (Character I)))
    (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)
    (hcop : (d-1).natAbs.Coprime p)
    (i₀ : I) (x : Character I ⧸ (B-1).range) : ProjectiveDiagonal I Lˣ :=
  (projectivePointsEquiv I Lˣ i₀).symm
    (Multiplicative.ofAdd (returnValue I e r p k b n d hd hreturn L psi hcop x))

include hreturn in
theorem returnPoint_evaluation (i₀ : I) (x : Character I ⧸ (B-1).range) (y : Cocharacter I) :
    (projectiveEvaluation I Lˣ (returnPoint I e r p k b n d hd hreturn L psi hcop i₀ x)).toAdd y=
      returnValue I e r p k b n d hd hreturn L psi hcop x y := by
  change ((projectivePointsEquiv I Lˣ i₀) ((projectivePointsEquiv I Lˣ i₀).symm _)).toAdd y=_
  rw [MulEquiv.apply_symm_apply]
  rfl

include hreturn in
theorem source_pairing_square (x : Cokernel J I v es p k b) (y : Cocharacter I) :
    characterValue J I v es p k hk b L psi x
      (CyclicLatticeCokernelR8.insert (Cocharacter I) r 0 y)=
      returnValue I e r p k b n d hd hreturn L psi hcop
        (cokernelMap I e q r x) y :=
  RationalLatticeDifferenceSquareR9.points_square (J→Character I) (Character I)
    f B (CyclicLatticeCokernelR8.total (Character I) (arrows I e q) r)
    (CyclicLatticeSourcePairingR9.zeroCoordinate (Character I) r) (difference_square I e q r)
    m n (q^m) d (scalar_ne_one J I v es p k hk b) hd
    (TypeAProductPeriodR9.primal_order_period J I v es q) hreturn
    (J→Cocharacter I) (Cocharacter I) (integralPairing J I) (pairing I)
    (CyclicLatticeCokernelR8.insert (Cocharacter I) r 0)
    (integralPairing_insert I r)
    (oppositeEnd J I v es p k b) G (adjoint J I v es p k b) (return_adjoint I e q r)
    L p psi (denominator_coprime J I v es p k hk b) hcop x y

theorem point_zero_evaluation (i₀ : I) (x : Cokernel J I v es p k b) (y : Cocharacter I) :
    (projectiveEvaluation I Lˣ (point J I v es p k hk b L psi i₀ x 0)).toAdd y=
      characterValue J I v es p k hk b L psi x
        (CyclicLatticeCokernelR8.insert (Cocharacter I) r 0 y) := by
  have h := congrArg (fun a : (J→Cocharacter I)→+Additive Lˣ=>
    a (CyclicLatticeCokernelR8.insert (Cocharacter I) r 0 y))
    (point_evaluation J I v es p k hk b L psi i₀ x)
  rw [TypeAProductTorusR8.projectiveEvaluationEquiv_apply] at h
  simpa [CyclicLatticeCokernelR8.insert,Pi.single_apply,apply_ite] using h

include hreturn in
theorem point_zero (i₀ : I) (x : Cokernel J I v es p k b) :
    point J I v es p k hk b L psi i₀ x 0=
      returnPoint I e r p k b n d hd hreturn L psi hcop i₀ (cokernelMap I e q r x) := by
  apply projectiveEvaluation_injective I Lˣ i₀
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro y
  rw [point_zero_evaluation,returnPoint_evaluation]
  exact source_pairing_square I e r p k hk b n d hd hreturn L psi hcop x y

end Feit.TypeAProductCyclicPointsR9
