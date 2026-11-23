import Feit.PositiveMatrixNilpotenceR2
import Mathlib.RingTheory.Artinian.Ring

/-! An actual adjoint-stable subalgebra of finite real or complex matrices
is semisimple. Finite-dimensionality gives Artinianity and nilpotence of its
genuine Jacobson radical. The checked positive-matrix argument kills that
radical, and the Artinian criterion gives semisimplicity.

No radical nilpotence or semisimplicity is assumed. This proves the analytic
algebra step of `red:positive-hecke`, but does not construct the specific
Hecke algebra's positive faithful representation or its rational splitting.
-/

noncomputable section
namespace Feit.PositiveMatrixSemisimplicityR2

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem starSubalgebra_isArtinian (A : StarSubalgebra 𝕜 (Matrix n n 𝕜)) :
    IsArtinianRing A := by
  let : Module.Finite 𝕜 A :=
    Module.Finite.of_injective A.subtype.toLinearMap Subtype.val_injective
  exact IsArtinianRing.of_finite 𝕜 A

theorem jacobson_eq_bot (A : StarSubalgebra 𝕜 (Matrix n n 𝕜)) :
    Ring.jacobson A = ⊥ := by
  let : IsArtinianRing A := starSubalgebra_isArtinian A
  have hnil : IsNilpotent (Ring.jacobson A).toTwoSided.asIdeal := by
    rw [Ideal.asIdeal_toTwoSided]
    exact IsSemiprimaryRing.isNilpotent
  have hz := PositiveMatrixNilpotenceR2.twoSidedIdeal_eq_bot_of_nilpotent
    A (Ring.jacobson A).toTwoSided hnil
  apply le_antisymm ?_ bot_le
  intro x hx
  have hx' : x ∈ (Ring.jacobson A).toTwoSided := (Ideal.mem_toTwoSided).mpr hx
  rw [hz] at hx'
  exact hx'

theorem starSubalgebra_isSemisimple (A : StarSubalgebra 𝕜 (Matrix n n 𝕜)) :
    IsSemisimpleRing A := by
  let : IsArtinianRing A := starSubalgebra_isArtinian A
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (jacobson_eq_bot A)

end Feit.PositiveMatrixSemisimplicityR2
