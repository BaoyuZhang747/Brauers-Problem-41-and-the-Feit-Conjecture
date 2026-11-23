import Feit.TypeAProductPeriodR9
import Feit.RationalLatticeSourceInjectivityR9
import Feit.SignedPrimeTorusDenominatorR8

/-! Native source-cokernel points in the actual product of projective
diagonal tori for a uniform signed prime-power word. Its scalar period,
prime-to-p denominator and perfect integral pairing are derived. The
constructed points are fixed and injective; exhaustion is not claimed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductLatticePointsR9
open TypeADiagonalLatticesR8 TypeAProductRootDatumR8 TypeAProductTorusR8
open TypeAProductPeriodR9
variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

def integralPairing : (J→Character I)→+(J→Cocharacter I)→+ℤ where
  toFun x := (productPairing J I x).toAddMonoidHom
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    exact congrArg (fun a : (J→Cocharacter I)→ₗ[ℤ]ℤ=>a y) (map_zero (productPairing J I))
  map_add' x z := by
    apply AddMonoidHom.ext
    intro y
    exact congrArg (fun a : (J→Cocharacter I)→ₗ[ℤ]ℤ=>a y) (map_add (productPairing J I) x z)

theorem integralPairing_bijective (i₀ : I) : Function.Bijective (integralPairing J I) := by
  constructor
  · intro x z h
    apply (left_bijective J I i₀).injective
    apply LinearMap.ext
    intro y
    exact congrArg (fun a : (J→Cocharacter I)→+ℤ=>a y) h
  · intro a
    obtain ⟨x,hx⟩ := (left_bijective J I i₀).surjective a.toIntLinearMap
    refine ⟨x,?_⟩
    apply AddMonoidHom.ext
    intro y
    exact congrArg (fun v : (J→Cocharacter I)→ₗ[ℤ]ℤ=>v y) hx

variable (v : Equiv.Perm J) (e : J→Equiv.Perm I)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "m" => orderOf (coordinatePermutation J I v e)
local notation "f" => primalEnd J I v e q

def oppositeEnd : AddMonoid.End (J→Cocharacter I) :=
  oppositePullback J I v e (fun _=>q)

theorem adjoint (x : J→Character I) (y : J→Cocharacter I) :
    integralPairing J I (f x) y=integralPairing J I x (oppositeEnd J I v e p k b y) :=
  opposite_adjoint J I v e (fun _=>q) x y

include hk in
theorem scalar_ne_one : ((q^m:ℤ):ℚ)≠1 := by
  simpa only [Int.cast_pow] using
    SignedPrimeTorusDenominatorR8.rational_power_ne_one p k m hk (orderOf_pos _) b

include hk in
theorem denominator_coprime : (q^m-1).natAbs.Coprime p :=
  SignedPrimeTorusDenominatorR8.denominator_coprime p k m hk (orderOf_pos _) b

abbrev Cokernel := (J→Character I) ⧸ (f-1).range

variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)

def characterValue : Cokernel J I v e p k b→+(J→Cocharacter I)→+Additive Lˣ :=
  RationalLatticeSourcePointsR8.points (J→Character I) (J→Cocharacter I) (integralPairing J I)
    f (oppositeEnd J I v e p k b) m (q^m) (scalar_ne_one J I v e p k hk b)
    (primal_order_period J I v e q) (adjoint J I v e p k b) L p psi
    (denominator_coprime J I v e p k hk b)

theorem characterValue_mk (x : J→Character I) (y : J→Cocharacter I) :
    (psi (Additive.toMul (characterValue J I v e p k hk b L psi
      (QuotientAddGroup.mk' (f-1).range x) y))).val=
      SignedComplexRootsR4.root (q^m-1)^
        (integralPairing J I (RationalLatticeDenominatorR8.numerator (J→Character I) f m x) y) :=
  RationalLatticeSourcePointsR8.points_mk_psi (J→Character I) (J→Cocharacter I) (integralPairing J I)
    f (oppositeEnd J I v e p k b) m (q^m) (scalar_ne_one J I v e p k hk b)
    (primal_order_period J I v e q) (adjoint J I v e p k b) L p psi
    (denominator_coprime J I v e p k hk b) x y

def point (i₀ : I) (x : Cokernel J I v e p k b) : ProjectivePoints J I Lˣ :=
  (projectiveEvaluationEquiv J I Lˣ i₀).symm (characterValue J I v e p k hk b L psi x)

theorem point_evaluation (i₀ : I) (x : Cokernel J I v e p k b) :
    projectiveEvaluationEquiv J I Lˣ i₀ (point J I v e p k hk b L psi i₀ x)=
      characterValue J I v e p k hk b L psi x :=
  (projectiveEvaluationEquiv J I Lˣ i₀).apply_symm_apply _

theorem point_fixed (i₀ : I) (x : Cokernel J I v e p k b) :
    projectivePointMap J I Lˣ v e (fun _=>q) i₀ (point J I v e p k hk b L psi i₀ x)=
      point J I v e p k hk b L psi i₀ x := by
  apply (projectiveEvaluationEquiv J I Lˣ i₀).injective
  apply AddMonoidHom.ext
  intro y
  rw [projectivePointMap_evaluation,point_evaluation]
  exact RationalLatticeSourcePointsR8.points_fixed (J→Character I) (J→Cocharacter I)
    (integralPairing J I) f (oppositeEnd J I v e p k b) m (q^m)
    (scalar_ne_one J I v e p k hk b) (primal_order_period J I v e q)
    (adjoint J I v e p k b) L p psi (denominator_coprime J I v e p k hk b) x y

theorem point_injective (i₀ : I) : Function.Injective (point J I v e p k hk b L psi i₀) := by
  intro x z h
  have he := congrArg (projectiveEvaluationEquiv J I Lˣ i₀) h
  rw [point_evaluation,point_evaluation] at he
  exact RationalLatticeSourceInjectivityR9.points_injective (J→Character I) (J→Cocharacter I)
    (integralPairing J I) (integralPairing_bijective J I i₀)
    f (oppositeEnd J I v e p k b) m (q^m) (scalar_ne_one J I v e p k hk b)
    (primal_order_period J I v e q) (adjoint J I v e p k b) L p psi
    (denominator_coprime J I v e p k hk b) he

end Feit.TypeAProductLatticePointsR9
