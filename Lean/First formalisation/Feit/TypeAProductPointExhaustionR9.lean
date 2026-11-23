import Feit.TypeAProductIntegralLogarithmR9
import Feit.TypeAProductOppositePeriodR9
import Feit.RationalLatticeSourceExhaustionR9

/-! Exhaustion of the actual fixed projective product torus by the literal
source lattice cokernel. Both scalar periods and integral logarithms are
derived on the actual carriers; the source-given psi remains the SAME one. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductPointExhaustionR9

theorem fixed_power {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]
    (g : AddMonoid.End Y) (chi : Y→+Z) (hfix : ∀y,chi (g y)=chi y)
    (m : ℕ) (y : Y) : chi ((g^m) y)=chi y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change chi (g ((g^m) y))=chi y
    rw [hfix,ih]

theorem fixed_torsion {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]
    (g : AddMonoid.End Y) (chi : Y→+Z) (hfix : ∀y,chi (g y)=chi y)
    (m : ℕ) (c : ℤ) (hperiod : g^m=c • (1 : AddMonoid.End Y))
    (y : Y) : (c-1) • chi y=0 := by
  have he := fixed_power g chi hfix m y
  rw [hperiod] at he
  change chi (c • y)=chi y at he
  rw [map_zsmul] at he
  rw [sub_smul,one_smul,he,sub_self]

def sourceComplex (L : Type*) [Field L] (p : ℕ)
    (psi : SourceFiniteFieldConventionR5.Convention L p) : Additive Lˣ→+Additive ℂˣ :=
  ((PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype.comp psi.toMonoidHom).toAdditive

open TypeADiagonalLatticesR8 TypeAProductRootDatumR8 TypeAProductTorusR8
open TypeAProductPeriodR9 TypeAProductLatticePointsR9
variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  (v : Equiv.Perm J) (e : J→Equiv.Perm I)
  (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "m" => orderOf (coordinatePermutation J I v e)
local notation "f" => primalEnd J I v e q
local notation "g" => TypeAProductLatticePointsR9.oppositeEnd J I v e p k b
variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem characterValue_exhaustive (i₀ : I) (chi : (J→Cocharacter I)→+Additive Lˣ)
    (hfix : ∀y,chi (g y)=chi y) :
    ∃x,characterValue J I v e p k hk b L psi x=chi := by
  have hg : g^m=q^m • (1 : AddMonoid.End (J→Cocharacter I)) :=
    TypeAProductOppositePeriodR9.opposite_order_period J I v e q
  have hd : q^m-1≠0 := sub_ne_zero.mpr
    (by exact_mod_cast scalar_ne_one J I v e p k hk b)
  let z := (sourceComplex L p psi).comp chi
  have htors (y : J→Cocharacter I) : (q^m-1) • z y=0 := by
    change (q^m-1) • sourceComplex L p psi (chi y)=0
    rw [←map_zsmul,fixed_torsion g chi hfix m (q^m) hg,map_zero]
  obtain ⟨a,ha⟩ := TypeAProductIntegralLogarithmR9.integral_logarithm J I i₀
    (q^m-1) hd z htors
  apply RationalLatticeSourceExhaustionR9.exists_point_of_logarithm
    (J→Character I) (J→Cocharacter I) (integralPairing J I)
    (integralPairing_bijective J I i₀) f g m (q^m)
    (scalar_ne_one J I v e p k hk b) (primal_order_period J I v e q)
    (adjoint J I v e p k b) L p psi (denominator_coprime J I v e p k hk b)
    chi hfix a
  intro y
  exact congrArg Additive.toMul (ha y)

theorem point_exhaustive (i₀ : I) (t : ProjectivePoints J I Lˣ)
    (ht : projectivePointMap J I Lˣ v e (fun _=>q) i₀ t=t) :
    ∃x,point J I v e p k hk b L psi i₀ x=t := by
  let chi := projectiveEvaluationEquiv J I Lˣ i₀ t
  have hfix (y : J→Cocharacter I) : chi (g y)=chi y := by
    change projectiveEvaluationEquiv J I Lˣ i₀ t (oppositePullback J I v e (fun _=>q) y)=_
    rw [←projectivePointMap_evaluation J I Lˣ v e (fun _=>q) i₀ t y,ht]
  obtain ⟨x,hx⟩ := characterValue_exhaustive J I v e p k hk b L psi i₀ chi hfix
  refine ⟨x,(projectiveEvaluationEquiv J I Lˣ i₀).injective ?_⟩
  rw [point_evaluation,hx]

def fixedPointEquiv (i₀ : I) : Cokernel J I v e p k b ≃
    {t : ProjectivePoints J I Lˣ // projectivePointMap J I Lˣ v e (fun _=>q) i₀ t=t} :=
  Equiv.ofBijective
    (fun x=>⟨point J I v e p k hk b L psi i₀ x,
      point_fixed J I v e p k hk b L psi i₀ x⟩)
    ⟨fun _ _ h=>point_injective J I v e p k hk b L psi i₀ (congrArg Subtype.val h),by
      intro t
      obtain ⟨x,hx⟩ := point_exhaustive J I v e p k hk b L psi i₀ t.val t.property
      exact ⟨x,Subtype.ext hx⟩⟩

end Feit.TypeAProductPointExhaustionR9
