import Feit.CarterThetaCoefficientReturnR14

/-! Generic coefficient-field transport of the original radical average.
The actual subgroup equivalence reindexes the sum and its denominator. The
same literal translation and rational normalization then transport as well. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.RadicalAverageTransportR14
open RadicalSemilinearReturnR13 RadicalAverageProductCompositionR14
open RadicalAverageTranslationR14 CarterThetaCoefficientReturnR14

variable {G : Type*} [Group G]

theorem card_map (a : MulAut G) (U : Subgroup G) :
    Nat.card (U.map a.toMonoidHom) = Nat.card U :=
  (Nat.card_congr (a.subgroupMap U).toEquiv).symm

variable {K V : Type*} [Field K] [Fintype G] [AddCommGroup V] [Module K V]

local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

theorem transport_radical (a : MulAut G) (T : Module.End K V) (U : Subgroup G) :
    (transport a T).comp (radical (K := K) U) =
      (radical (K := K) (U.map a.toMonoidHom)).comp (transport a T) := by
  apply LinearMap.ext
  intro f
  funext x
  change T (∑ u : U, f ((u : G)⁻¹ * a.symm x)) =
    ∑ z : U.map a.toMonoidHom, T (f (a.symm ((z : G)⁻¹ * x)))
  rw [map_sum]
  apply Fintype.sum_equiv (a.subgroupMap U).toEquiv
  intro u
  change T (f ((u : G)⁻¹ * a.symm x)) =
    T (f (a.symm ((a (u : G))⁻¹ * x)))
  rw [map_mul, map_inv, a.symm_apply_apply]

theorem transport_average (a : MulAut G) (T : Module.End K V) (U : Subgroup G) :
    (transport a T).comp (average (K := K) U) =
      (average (K := K) (U.map a.toMonoidHom)).comp (transport a T) := by
  unfold average
  rw [LinearMap.comp_smul, LinearMap.smul_comp, transport_radical, card_map]

theorem transport_average_of_map_eq (a : MulAut G) (T : Module.End K V)
    (U W : Subgroup G) (hU : U.map a.toMonoidHom = W) :
    (transport a T).comp (average (K := K) U) =
      (average (K := K) W).comp (transport a T) := by
  simpa only [hU] using transport_average a T U

theorem transport_translate (a : MulAut G) (T : Module.End K V) (n : G) :
    (transport a T).comp (translate (K := K) n) =
      (translate (K := K) (a n)).comp (transport a T) := by
  apply LinearMap.ext
  intro f
  funext x
  change T (f (n⁻¹ * a.symm x)) = T (f (a.symm ((a n)⁻¹ * x)))
  rw [map_mul, map_inv, a.symm_apply_apply]

theorem transport_theta (a : MulAut G) (T : Module.End K V)
    (U : Subgroup G) (n : G) :
    (transport a T).comp (theta (K := K) U n) =
      (theta (K := K) (U.map a.toMonoidHom) (a n)).comp (transport a T) := by
  unfold theta
  calc
    _ = ((transport a T).comp (average (K := K) U)).comp
        (translate (K := K) n) := rfl
    _ = ((average (K := K) (U.map a.toMonoidHom)).comp (transport a T)).comp
        (translate (K := K) n) := by rw [transport_average]
    _ = (average (K := K) (U.map a.toMonoidHom)).comp
        ((transport a T).comp (translate (K := K) n)) := rfl
    _ = (average (K := K) (U.map a.toMonoidHom)).comp
        ((translate (K := K) (a n)).comp (transport a T)) := by rw [transport_translate]
    _ = _ := rfl

theorem transport_rationalTheta [CharZero K] (a : MulAut G) (T : Module.End K V)
    (U : Subgroup G) (n : G) (s : ℚ) :
    (transport a T).comp (rationalTheta (K := K) U n s) =
      (rationalTheta (K := K) (U.map a.toMonoidHom) (a n) s).comp (transport a T) := by
  unfold rationalTheta
  rw [LinearMap.comp_smul, LinearMap.smul_comp, transport_theta]

end Feit.RadicalAverageTransportR14
