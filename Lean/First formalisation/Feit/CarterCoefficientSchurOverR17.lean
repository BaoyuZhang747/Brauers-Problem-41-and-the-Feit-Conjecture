import Feit.CoefficientMatrixSchurR2
import Feit.CarterCoefficientIntertwinerR15

/-! Two coefficient intertwiners for the same original Levi action differ
by a scalar in the original field. Absolute irreducibility is checked through
the given embedding; no field automorphism is extended to the complex field. -/
noncomputable section
namespace Feit.CarterCoefficientSchurOverR17
open CarterCoefficientIntertwinerR15

variable {K G I : Type*} [Field K] [Group G] [Fintype I] [DecidableEq I]
  [Nonempty I] (φ : K →+* ℂ) (L : Subgroup G)
  (ρ : Representation K L (I → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))

include φ in
theorem linearMap_scalar_of_covariance (S : (Module.End K (I → K))ˣ)
    (hS : ∀ (l : L) (v : I → K),
      S.val (ρ (inverseLeviAction L n hn l) v) = ρ l (S.val v))
    (T : Module.End K (I → K))
    (hT : ∀ (l : L) (v : I → K),
      T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v)) :
    ∃ c : K, T = c • S.val := by
  have hleft (v : I → K) : S.val ((S⁻¹).val v) = v :=
    LinearMap.congr_fun S.val_inv v
  have hright (v : I → K) : (S⁻¹).val (S.val v) = v :=
    LinearMap.congr_fun S.inv_val v
  have hinv (l : L) (v : I → K) :
      (S⁻¹).val (ρ l v) = ρ (inverseLeviAction L n hn l) ((S⁻¹).val v) := by
    apply (LinearMap.GeneralLinearGroup.toLinearEquiv S).injective
    change S.val ((S⁻¹).val (ρ l v)) =
      S.val (ρ (inverseLeviAction L n hn l) ((S⁻¹).val v))
    rw [hleft, hS, hleft]
  have hcomm (l : L) : (T * (S⁻¹).val) * ρ l = ρ l * (T * (S⁻¹).val) := by
    apply LinearMap.ext
    intro v
    change T ((S⁻¹).val (ρ l v)) = ρ l (T ((S⁻¹).val v))
    rw [hinv, hT]
  obtain ⟨c, hc⟩ := ProjectiveMatrixDuality.scalar_matrix_over_of_commutes φ ρ
    (LinearMap.toMatrixAlgEquiv' (T * (S⁻¹).val))
    (fun l => by simpa only [map_mul] using congrArg LinearMap.toMatrixAlgEquiv' (hcomm l))
  have hc' : T * (S⁻¹).val = c • (1 : Module.End K (I → K)) := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    simpa only [map_smul, map_one] using hc
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro v
  change T v = c • S.val v
  have hv := LinearMap.congr_fun hc' (S.val v)
  change T ((S⁻¹).val (S.val v)) = c • S.val v at hv
  simpa only [hright] using hv

end Feit.CarterCoefficientSchurOverR17
