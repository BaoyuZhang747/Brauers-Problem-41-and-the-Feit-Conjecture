import Feit.ResidueBrauerCharacter
import Feit.LiftedSimpleTraceIndependence

/-! Genuine irreducible Brauer functions are linearly independent. Their
actual integral root sums reduce to modular traces. A nonzero trace
determinant therefore remains nonzero in the fraction field; this avoids
any unrelated choice of a root-group isomorphism or an independence input. -/

noncomputable section
namespace Feit.ResidueBrauerCharacter

open SimpleRepresentationClasses

universe u
variable {p : ℕ} {O k K G : Type u}
  [CommRing O] [Field k] [Algebra O k] [Field K] [Algebra O K]
  [Group G] [Finite G] [IsAlgClosed k] [CharP k p]
  (hp : p.Prime) (r : CompatibleResidueRootLift O k (primeRegularExponent p G))
  (hinj : Function.Injective (algebraMap O K))

include hp hinj in
theorem exists_character_det_ne_zero :
    ∃ x : Class k G → PrimeRegularElement (G := G) p,
      Matrix.det (fun i j => character (K := K) r (representation k G i) (x j)) ≠ 0 := by
  classical
  exact LiftedSimpleTraceIndependence.exists_evaluation_det_ne_zero hp
    (algebraMap O k) (algebraMap O K) hinj
    (fun c => integralValue r (representation k G c))
    (fun c g => reduce_integralValue hp r (representation k G c) g)

include hp hinj in
theorem simpleCharacters_linearIndependent :
    LinearIndependent K (fun c : Class k G => character (K := K) r (representation k G c)) := by
  exact LiftedSimpleTraceIndependence.linearIndependent hp
    (algebraMap O k) (algebraMap O K) hinj
    (fun c => integralValue r (representation k G c))
    (fun c g => reduce_integralValue hp r (representation k G c) g)

/-- The genuine integer character map on actual simple-class coordinates. -/
def integralCharacterMap : (Class k G →₀ ℤ) →ₗ[ℤ] (PrimeRegularElement (G := G) p → K) :=
  Finsupp.linearCombination ℤ (fun c => character (K := K) r (representation k G c))

include hp hinj in
theorem integralCharacterMap_injective [CharZero K] :
    Function.Injective (integralCharacterMap (K := K) r) :=
  (simpleCharacters_linearIndependent hp r hinj).restrict_scalars' ℤ

end Feit.ResidueBrauerCharacter
