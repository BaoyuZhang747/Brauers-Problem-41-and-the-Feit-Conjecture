import Feit.CarterCoefficientSchurOverR17
import Feit.RadicalSemilinearReturnR13

/-! The same lower coefficient return acts on the actual coefficient
intertwiner line. The scalar is derived over K by absolute Schur. -/
noncomputable section
namespace Feit.CarterCoefficientSemilinearR17
open CarterCoefficientIntertwinerR15 CoinducedSemilinearReturnR13
open RadicalAverageTranslationR14 RadicalSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G I : Type*} [Field K] [Group G] [Fintype I] [DecidableEq I]
  [Nonempty I] (φ : K →+* ℂ) (L : Subgroup G)
  (ρ : Representation K L (I → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (S : (Module.End K (I → K))ˣ)
  (hS : ∀ (l : L) (v : I → K),
    S.val (ρ (inverseLeviAction L n hn l) v) = ρ l (S.val v))
  (γ : K ≃+* K) (A : (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K))
  (hA : ∀ (l : L) (v : I → K), A (ρ l v) = ρ l (A v))

include φ hA hS in
theorem exists_scalar_return : ∃ c : K, ∀ v, A (S.val v) = c • S.val (A v) := by
  have hinv (l : L) (v : I → K) : A.symm (ρ l v) = ρ l (A.symm v) := by
    apply A.injective
    rw [A.apply_symm_apply, hA, A.apply_symm_apply]
  have hconj (l : L) (v : I → K) :
      A.conjRingEquiv S.val (ρ (inverseLeviAction L n hn l) v) =
        ρ l (A.conjRingEquiv S.val v) := by
    change A (S.val (A.symm (ρ (inverseLeviAction L n hn l) v))) =
      ρ l (A (S.val (A.symm v)))
    rw [hinv, hS, hA]
  obtain ⟨c, hc⟩ := CarterCoefficientSchurOverR17.linearMap_scalar_of_covariance
    φ L ρ n hn S hS (A.conjRingEquiv S.val) hconj
  refine ⟨c, fun v => ?_⟩
  have hv := LinearMap.congr_fun hc (A v)
  change A (S.val (A.symm (A v))) = c • S.val (A v) at hv
  simpa only [A.symm_apply_apply] using hv

section Average
variable [Fintype G]

theorem pointwise_theta (U : Subgroup G) (f : G → I → K) :
    pointwise γ A (theta (K := K) U n f) =
      theta (K := K) U n (pointwise γ A f) := by
  exact pointwise_normalized_radical γ A U (Nat.card U) (translate n f)

include φ hA hS in
theorem coefficientTheta_return (U : Subgroup G) :
    ∃ c : K, ∀ f : G → I → K,
      pointwise γ A (coefficientTheta U n S.val f) =
        c • coefficientTheta U n S.val (pointwise γ A f) := by
  obtain ⟨c, hc⟩ := exists_scalar_return φ L ρ n hn S hS γ A hA
  refine ⟨c, fun f => ?_⟩
  have ht := pointwise_theta n γ A U f
  funext x
  change A (S.val (theta (K := K) U n f x)) =
    c • S.val (theta (K := K) U n (pointwise γ A f) x)
  rw [hc]
  exact congrArg (fun v => c • S.val v) (congrFun ht x)

end Average
end Feit.CarterCoefficientSemilinearR17
