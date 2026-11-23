import Feit.CarterCoefficientIntertwinerR15
import Feit.CarterRepresentativeChangeR14

/-! The actual inducing-group correction to a coefficient average when its
representative changes on the right. The same coefficient is retained. -/
noncomputable section
namespace Feit.CoefficientThetaRepresentativeChangeR17
open CarterCoefficientIntertwinerR15 RadicalAverageTranslationR14
open ParabolicLeviProjectionR13

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

theorem right_covariance (L : Subgroup G) (rho : Representation K L V)
    (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G)) (t : L)
    (T : Module.End K V)
    (hT : ∀ l x, T (rho (inverseLeviAction L (n * (t : G))
      ((Subgroup.normalizer (L : Set G)).mul_mem hn (L.le_normalizer t.property)) l) x) =
        rho l (T x)) :
    ∀ l x, (T * rho t⁻¹) (rho (inverseLeviAction L n hn l) x) =
      rho l ((T * rho t⁻¹) x) := by
  intro l x
  have ha : t⁻¹ * inverseLeviAction L n hn l =
      inverseLeviAction L (n * (t : G))
        ((Subgroup.normalizer (L : Set G)).mul_mem hn (L.le_normalizer t.property)) l * t⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inverseLeviAction_val]
    group
  have hv := congrArg (fun a : L => rho a x) ha
  simp only [map_mul, Module.End.mul_apply] at hv
  change T (rho t⁻¹ (rho (inverseLeviAction L n hn l) x)) = rho l (T (rho t⁻¹ x))
  rw [hv, hT]

variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (rho : Representation K L V)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G)) (t : L)
  (T : Module.End K V)
  (hT : ∀ l x, T (rho (inverseLeviAction L (n * (t : G))
    ((Subgroup.normalizer (L : Set G)).mul_mem hn (L.le_normalizer t.property)) l) x) =
      rho l (T x))

theorem coefficientThetaMap_right_source :
    coefficientThetaMap P L U hLP hUP hdis hfactor rho (n * (t : G))
      ((Subgroup.normalizer (L : Set G)).mul_mem hn (L.le_normalizer t.property)) T hT =
    coefficientThetaMap P L U hLP hUP hdis hfactor rho n hn (T * rho t⁻¹)
      (right_covariance L rho n hn t T hT) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change T (theta (K := K) U (n * (t : G)) f.val x) =
    T (rho t⁻¹ (theta (K := K) U n f.val x))
  have hf := CarterRepresentativeChangeR14.theta_right_source P
    (inflate P L U hLP hUP hdis hfactor rho) U n (Subgroup.inclusion hLP t) f x
  change theta (K := K) U (n * (t : G)) f.val x =
    inflate P L U hLP hUP hdis hfactor rho (Subgroup.inclusion hLP t⁻¹)
      (theta (K := K) U n f.val x) at hf
  have hl := inflate_levi P L U hLP hUP hdis hfactor rho t⁻¹
  exact congrArg T (hf.trans (congrArg (fun A : Module.End K V =>
    A (theta (K := K) U n f.val x)) hl))

end Feit.CoefficientThetaRepresentativeChangeR17
