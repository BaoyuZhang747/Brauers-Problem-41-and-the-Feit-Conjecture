import Feit.CarterCoefficientIntertwinerR15
import Feit.RadicalAverageTransportR14

/-! Literal coefficient products and inverse conjugation for Carter averages.
No choice of coefficient intertwiners is made coherent here. -/
noncomputable section
namespace Feit.CoefficientThetaCompositionR17
open CarterCoefficientIntertwinerR15 RadicalAverageTranslationR14

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

theorem inverseLeviAction_mul (L : Subgroup G) (n m : G)
    (hn : n ∈ Subgroup.normalizer (L : Set G))
    (hm : m ∈ Subgroup.normalizer (L : Set G)) (l : L) :
    inverseLeviAction L (n * m) ((Subgroup.normalizer (L : Set G)).mul_mem hn hm) l =
      inverseLeviAction L m hm (inverseLeviAction L n hn l) := by
  apply Subtype.ext
  simp only [inverseLeviAction_val]
  group

theorem coefficient_covariance_mul (L : Subgroup G) (rho : Representation K L V)
    (n m : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
    (hm : m ∈ Subgroup.normalizer (L : Set G))
    (T S : Module.End K V)
    (hT : ∀ l v, T (rho (inverseLeviAction L n hn l) v) = rho l (T v))
    (hS : ∀ l v, S (rho (inverseLeviAction L m hm l) v) = rho l (S v)) :
    ∀ l v, (T * S) (rho (inverseLeviAction L (n * m)
      ((Subgroup.normalizer (L : Set G)).mul_mem hn hm) l) v) = rho l ((T * S) v) := by
  intro l v
  change T (S (rho (inverseLeviAction L (n * m) _ l) v)) = rho l (T (S v))
  rw [inverseLeviAction_mul L n m hn hm l, hS, hT]

theorem theta_compLeft (U : Subgroup G) (n : G) (T : Module.End K V)
    (f : G → V) :
    theta (K := K) U n (T.compLeft G f) = T.compLeft G (theta (K := K) U n f) := by
  have hU : U.map (1 : MulAut G).toMonoidHom = U := by
    change U.map (MonoidHom.id G) = U
    exact Subgroup.map_id U
  have h := RadicalAverageTransportR14.transport_theta (1 : MulAut G) T U n
  rw [hU] at h
  exact (LinearMap.congr_fun h f).symm

theorem coefficientTheta_comp_apply (U : Subgroup G) (n m : G)
    (T S : Module.End K V) (f : G → V) :
    coefficientTheta U n T (coefficientTheta U m S f) =
      (T * S).compLeft G (theta (K := K) U n (theta (K := K) U m f)) := by
  change T.compLeft G (theta (K := K) U n
    (S.compLeft G (theta (K := K) U m f))) = _
  rw [theta_compLeft]
  rfl

end Feit.CoefficientThetaCompositionR17
