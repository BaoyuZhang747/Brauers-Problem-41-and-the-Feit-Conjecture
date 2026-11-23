import Feit.CarterThetaCoefficientReturnR14
import Feit.CoinducedTransportBaseChangeR13

/-! Faithful coefficient inclusion commutes with the literal rational Carter
average and source inverse-pullback formula. Period reflection is pointwise on
the image; no irreducibility of the induced representation is required. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterThetaCoefficientEmbeddingR16
open CarterThetaCoefficientReturnR14 RadicalAverageTranslationR14
open RadicalSemilinearReturnR13

variable {K F G I : Type*} [Field K] [Field F] [Algebra K F]
  [CharZero K] [CharZero F] [Group G] [Fintype G]
  [Fintype I] [DecidableEq I]

local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

def mapFunction (f : G → I → K) : G → I → F :=
  fun x i => algebraMap K F (f x i)

theorem mapFunction_injective : Function.Injective (mapFunction (K := K) (F := F)
    (G := G) (I := I)) := by
  intro f g h
  funext x i
  apply (algebraMap K F).injective
  exact congrArg (fun a => a x i) h

theorem rationalTheta_map (U : Subgroup G) (n : G) (z : ℚ) (f : G → I → K) :
    mapFunction (F := F) (rationalTheta (K := K) U n z f) =
      rationalTheta (K := F) U n z (mapFunction f) := by
  funext x i
  simp only [mapFunction, rationalTheta, LinearMap.smul_apply, Pi.smul_apply,
    theta_apply, Finset.sum_apply, smul_eq_mul, map_mul, map_ratCast,
    map_inv₀, map_natCast, map_sum]

theorem transport_map (a : MulAut G) (T : Module.End K (I → K))
    (f : G → I → K) :
    mapFunction (F := F) (transport a T f) =
      transport a (CoinducedTransportBaseChangeR13.operator (F := F) T)
        (mapFunction f) := by
  funext x
  exact (CoinducedTransportBaseChangeR13.operator_apply T (f (a.symm x))).symm

variable (U : Subgroup G) (n : G) (z : ℚ) (a : MulAut G)
  (T : Module.End K (I → K))

local notation "DK" => LinearMap.comp (rationalTheta (K := K) U n z) (transport a T)
local notation "DF" => LinearMap.comp (rationalTheta (K := F) U n z)
  (transport a (CoinducedTransportBaseChangeR13.operator (F := F) T))

theorem formula_map (f : G → I → K) :
    mapFunction (F := F) (DK f) = DF (mapFunction f) := by
  change mapFunction (rationalTheta (K := K) U n z (transport a T f)) = _
  rw [rationalTheta_map, transport_map]
  rfl

theorem formula_pow_map (r : ℕ) (f : G → I → K) :
    mapFunction (F := F) ((DK ^ r) f) = (DF ^ r) (mapFunction f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [pow_succ', Module.End.mul_apply]
    rw [formula_map, ih]

theorem formula_period_reflect (r : ℕ) (f : G → I → K)
    (h : (DF ^ r) (mapFunction f) = mapFunction f) :
    (DK ^ r) f = f := by
  apply mapFunction_injective (F := F)
  exact (formula_pow_map U n z a T r f).trans h

end Feit.CarterThetaCoefficientEmbeddingR16
