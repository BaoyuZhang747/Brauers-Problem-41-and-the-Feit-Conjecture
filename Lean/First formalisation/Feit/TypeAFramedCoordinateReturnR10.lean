import Feit.TypeAFramePolynomialConjugationR9
import Mathlib.Logic.Function.Iterate

/-! Exact coordinate-zero transport through the explicitly constructed frames.
The generic return premise is displayed; applications must discharge it using
the actual cyclic matrix return. Frame zero equal to one is the literal
normalization and no finite-frame period or inverse coefficient map is used. -/
noncomputable section
namespace Feit.TypeAFramedCoordinateReturnR10
open Matrix TypeATorusForwardConjugationR8 TypeAFramePolynomialConjugationR9
variable (J I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (step : J→ℕ) (graph : J→Bool) (perm : J→Equiv.Perm I) (source : J→J)
  (H : J→GeneralLinearGroup I L)
  (A : Type) [CommRing A] [Algebra L A]

/-- The constructed correction transports every forward product iterate. -/
theorem polynomial_iterate (m : ℕ) (g : J→GeneralLinearGroup I A) :
    (polynomial J I L p step graph perm source H A)^[m]
      (fun j=>GeneralLinearGroup.map (algebraMap L A) (H j)*g j*
        (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹)=
    (fun j=>GeneralLinearGroup.map (algebraMap L A) (H j)*
      ((fun x j=>matrixWord L I p (step j) (graph j) (perm j) A (x (source j)))^[m] g) j*
        (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹) := by
  have hs : Function.Semiconj
      (fun x j=>GeneralLinearGroup.map (algebraMap L A) (H j)*x j*
        (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹)
      (fun x j=>matrixWord L I p (step j) (graph j) (perm j) A (x (source j)))
      (polynomial J I L p step graph perm source H A) :=
    fun x=>(conjugation_square J I L p step graph perm source H A x).symm
  exact (hs.iterate_right m g).symm

/-- Actual frame construction preserves a normalized coordinate return. -/
theorem coordinate_return (j₀ : J) (hzero : H j₀=1) (m : ℕ)
    (ret : GeneralLinearGroup I A→GeneralLinearGroup I A)
    (hreturn : ∀g : J→GeneralLinearGroup I A,
      ((fun x j=>matrixWord L I p (step j) (graph j) (perm j) A (x (source j)))^[m] g) j₀=
        ret (g j₀))
    (g : J→GeneralLinearGroup I A) :
    ((polynomial J I L p step graph perm source H A)^[m] g) j₀=ret (g j₀) := by
  let x : J→GeneralLinearGroup I A := fun j=>
    (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹*g j*
      GeneralLinearGroup.map (algebraMap L A) (H j)
  have hx : (fun j=>GeneralLinearGroup.map (algebraMap L A) (H j)*x j*
      (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹)=g := by
    funext j
    dsimp [x]
    group
  have he := congrFun (polynomial_iterate J I L p step graph perm source H A m x) j₀
  rw [hx,hreturn] at he
  simpa only [x,hzero,map_one,inv_one,one_mul,mul_one] using he

end Feit.TypeAFramedCoordinateReturnR10
