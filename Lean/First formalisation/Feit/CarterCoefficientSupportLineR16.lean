import Feit.CoinducedSupportEvaluationR16
import Feit.CarterCoefficientDoubleCosetSupportR15
import Feit.CarterCoefficientSchurR15

/-! The actual coefficient-average operator spans its one-double-coset support
space. Evaluation has original lower covariance; Schur supplies its scalar.
Full support spanning and Hecke multiplication are separate. -/
noncomputable section
open scoped Classical
namespace Feit.CarterCoefficientSupportLineR16
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CarterCoefficientIntertwinerR15 CarterCoefficientSupportR15
open CarterCoefficientDoubleCosetSupportR15 ParabolicLeviProjectionR13

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation ℂ L V)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))

local notation "X" => inflate P L U hLP hUP hdis hfactor ρ
local notation "R" => coind P.subtype X

theorem kernel_levi_covariance (A : IntertwiningMap R R) (l : L) (v : V) :
    kernel P X A n (ρ (inverseLeviAction L n hn l) v) =
      ρ l (kernel P X A n v) := by
  have he : n * (Subgroup.inclusion hLP (inverseLeviAction L n hn l) : G) =
      (Subgroup.inclusion hLP l : G) * n := by
    change n * (inverseLeviAction L n hn l : G) = (l : G) * n
    rw [inverseLeviAction_val]
    group
  calc
    _ = kernel P X A n (X (Subgroup.inclusion hLP (inverseLeviAction L n hn l)) v) := by
      rw [inflate_levi]
    _ = kernel P X A (n * (Subgroup.inclusion hLP (inverseLeviAction L n hn l) : G)) v :=
      (kernel_right P X A n (Subgroup.inclusion hLP (inverseLeviAction L n hn l)) v).symm
    _ = kernel P X A ((Subgroup.inclusion hLP l : G) * n) v := by rw [he]
    _ = X (Subgroup.inclusion hLP l) (kernel P X A n v) :=
      kernel_left P X A (Subgroup.inclusion hLP l) n v
    _ = _ := by rw [inflate_levi]

variable [IsIrreducible ρ]

theorem linearMap_scalar_of_covariance (S : (Module.End ℂ V)ˣ)
    (hS : ∀ (l : L) (v : V), S.val (ρ (inverseLeviAction L n hn l) v) = ρ l (S.val v))
    (T : Module.End ℂ V)
    (hT : ∀ (l : L) (v : V), T (ρ (inverseLeviAction L n hn l) v) = ρ l (T v)) :
    ∃ c : ℂ, T = c • S.val := by
  letI : FiniteDimensional ℂ V :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible ρ
  have hleft (v : V) : S.val ((S⁻¹).val v) = v := LinearMap.congr_fun S.val_inv v
  have hright (v : V) : (S⁻¹).val (S.val v) = v := LinearMap.congr_fun S.inv_val v
  have hinv (l : L) (v : V) :
      (S⁻¹).val (ρ l v) = ρ (inverseLeviAction L n hn l) ((S⁻¹).val v) := by
    apply (LinearMap.GeneralLinearGroup.toLinearEquiv S).injective
    change S.val ((S⁻¹).val (ρ l v)) =
      S.val (ρ (inverseLeviAction L n hn l) ((S⁻¹).val v))
    rw [hleft, hS, hleft]
  have hc (l : L) : (T.comp (S⁻¹).val).comp (ρ l) =
      (ρ l).comp (T.comp (S⁻¹).val) := by
    apply LinearMap.ext
    intro v
    change T ((S⁻¹).val (ρ l v)) = ρ l (T ((S⁻¹).val v))
    rw [hinv, hT]
  obtain ⟨c, hc⟩ := scalar_linearMap_of_commutes ρ (T.comp (S⁻¹).val) hc
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro v
  change T v = c • S.val v
  have hv := LinearMap.congr_fun hc (S.val v)
  change T ((S⁻¹).val (S.val v)) = c • S.val v at hv
  simpa only [hright] using hv

theorem exists_scalar_of_support (S : (Module.End ℂ V)ˣ)
    (hS : ∀ (l : L) (v : V), S.val (ρ (inverseLeviAction L n hn l) v) = ρ l (S.val v))
    (hinter : U.map (MulAut.conj n⁻¹).toMonoidHom ⊓ P ≤ U)
    (A : IntertwiningMap R R)
    (hA : ∀ v x, (¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) →
      kernel P X A x v = 0) :
    ∃ c : ℂ, A = c • coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn S.val hS := by
  let M := coefficientThetaMap P L U hLP hUP hdis hfactor ρ n hn S.val hS
  obtain ⟨d, hd⟩ := linearMap_scalar_of_covariance L ρ n hn S hS
    (kernel P X A n) (kernel_levi_covariance P L U hLP hUP hdis hfactor ρ n hn A)
  let a : ℂ := (Nat.card U : ℂ)⁻¹ * ((overlap P U n).card : ℂ)
  have ha : a ≠ 0 := mul_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := U)).ne'))
    (Nat.cast_ne_zero.mpr (overlap_card_pos P U n).ne')
  refine ⟨d / a, ?_⟩
  apply hom_ext_of_doubleCoset P X n A ((d / a) • M) hA
  · intro v x hx
    change (d / a) • (M (supportedUnit P X v)).val x = 0
    rw [coefficientThetaMap_supportedUnit_eq_zero P L U hLP hUP hdis hfactor ρ n hn S.val hS v x hx,
      smul_zero]
  · apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun hd v
    change kernel P X A n v = d • S.val v at hv
    change kernel P X A n v = (d / a) • (M (supportedUnit P X v)).val n
    have hm := coefficientThetaMap_supportedUnit P L U hLP hUP hdis hfactor ρ n hn S.val hS hinter v
    change (M (supportedUnit P X v)).val n = a • S.val v at hm
    rw [hv, hm, smul_smul, div_mul_cancel₀ d ha]

end Feit.CarterCoefficientSupportLineR16
