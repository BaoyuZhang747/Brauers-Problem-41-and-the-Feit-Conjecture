import Feit.RadicalAverageTransportR14
import Feit.CoefficientTransportPowerR14
import Mathlib.Data.Rat.Cast.Lemmas

/-! The actual ordered-average expansion of a transported average power.
The factors need not commute or be units. No collapse of the ordered product,
geometric gallery identity, or return period is assumed. -/
noncomputable section
namespace Feit.RadicalAverageIterateR14
open RadicalSemilinearReturnR13 RadicalAverageProductCompositionR14
open RadicalAverageTransportR14 CoefficientTransportPowerR14

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

/-- Factors are appended in the order U, a(U), ..., a^(m-1)(U). -/
def orderedAverages (a : MulAut G) (U : Subgroup G) : ℕ → Module.End K (G → V)
  | 0 => 1
  | m + 1 => orderedAverages a U m * average (K := K) (U.map (a ^ m).toMonoidHom)

theorem average_transport_pow (a : MulAut G) (T : Module.End K V)
    (U : Subgroup G) (m : ℕ) :
    (average (K := K) U * transport a T) ^ m =
      orderedAverages (K := K) a U m * transport (a ^ m) (T ^ m) := by
  induction m with
  | zero => simp only [pow_zero, orderedAverages, transport_one, one_mul]
  | succ m ih =>
    rw [pow_succ, ih]
    change (orderedAverages (K := K) a U m * transport (a ^ m) (T ^ m)) *
        (average (K := K) U * transport a T) =
      (orderedAverages (K := K) a U m * average (K := K) (U.map (a ^ m).toMonoidHom)) *
        transport (a ^ (m + 1)) (T ^ (m + 1))
    have hc := transport_average (a ^ m) (T ^ m) U
    change transport (a ^ m) (T ^ m) * average (K := K) U =
      average (K := K) (U.map (a ^ m).toMonoidHom) * transport (a ^ m) (T ^ m) at hc
    calc
      _ = orderedAverages (K := K) a U m *
          ((transport (a ^ m) (T ^ m) * average (K := K) U) * transport a T) := by
            simp only [mul_assoc]
      _ = orderedAverages (K := K) a U m *
          ((average (K := K) (U.map (a ^ m).toMonoidHom) *
            transport (a ^ m) (T ^ m)) * transport a T) := by rw [hc]
      _ = (orderedAverages (K := K) a U m *
          average (K := K) (U.map (a ^ m).toMonoidHom)) *
          (transport (a ^ m) (T ^ m) * transport a T) := by simp only [mul_assoc]
      _ = _ := by simp only [transport_mul, pow_succ]

theorem scaled_average_transport_pow (c : K) (a : MulAut G) (T : Module.End K V)
    (U : Subgroup G) (m : ℕ) :
    (((c • average (K := K) U).comp (transport a T)) ^ m) =
      c ^ m • ((orderedAverages (K := K) a U m).comp (transport (a ^ m) (T ^ m))) := by
  rw [LinearMap.smul_comp]
  change (c • (average (K := K) U * transport a T)) ^ m =
    c ^ m • (orderedAverages (K := K) a U m * transport (a ^ m) (T ^ m))
  rw [smul_pow, average_transport_pow]

theorem rational_average_transport_pow [CharZero K] (s : ℚ) (a : MulAut G)
    (T : Module.End K V) (U : Subgroup G) (m : ℕ) :
    ((((s : K) • average (K := K) U).comp (transport a T)) ^ m) =
      ((s ^ m : ℚ) : K) •
        ((orderedAverages (K := K) a U m).comp (transport (a ^ m) (T ^ m))) := by
  simpa only [Rat.cast_pow] using scaled_average_transport_pow (s : K) a T U m

end Feit.RadicalAverageIterateR14
