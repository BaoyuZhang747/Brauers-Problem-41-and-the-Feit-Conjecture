import Feit.TypeATorusForwardConjugationR8

/-! The explicit frame correction has a literal polynomial conjugation square
over every coefficient algebra. This construction does not assume the square
as a new premise and is independent of any paired-domain source proposal. -/
noncomputable section
namespace Feit.TypeAFramePolynomialConjugationR9
open Matrix TypeATorusForwardConjugationR8
variable (J I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (step : J → ℕ) (graph : J → Bool) (perm : J → Equiv.Perm I)
  (source : J → J) (H : J → GeneralLinearGroup I L)

/-- Target frame times the inverse of the forward image of the source frame. -/
def inner (j : J) : GeneralLinearGroup I L :=
  H j * (matrixWord L I p (step j) (graph j) (perm j) L (H (source j)))⁻¹

variable (A : Type) [CommRing A] [Algebra L A]

theorem inner_base (j : J) :
    GeneralLinearGroup.map (algebraMap L A) (inner J I L p step graph perm source H j)=
      GeneralLinearGroup.map (algebraMap L A) (H j) *
        (matrixWord L I p (step j) (graph j) (perm j) A
          (GeneralLinearGroup.map (algebraMap L A) (H (source j))))⁻¹ := by
  unfold inner
  rw [map_mul,map_inv]
  have hn := matrixWord_natural L I p (step j) (graph j) (perm j) L A
    (Algebra.ofId L A) (H (source j))
  have hf : (Algebra.ofId L A).toRingHom=algebraMap L A := rfl
  rw [hf] at hn
  rw [hn]

/-- The actual corrected polynomial product map. -/
def polynomial (g : J → GeneralLinearGroup I A) : J → GeneralLinearGroup I A :=
  fun j => GeneralLinearGroup.map (algebraMap L A) (inner J I L p step graph perm source H j) *
    matrixWord L I p (step j) (graph j) (perm j) A (g (source j)) *
    (GeneralLinearGroup.map (algebraMap L A) (inner J I L p step graph perm source H j))⁻¹

/-- Every matrix, not only a diagonal tuple, satisfies the frame square. -/
theorem conjugation_square (g : J → GeneralLinearGroup I A) :
    polynomial J I L p step graph perm source H A
      (fun j => GeneralLinearGroup.map (algebraMap L A) (H j) * g j *
        (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹)=
    (fun j => GeneralLinearGroup.map (algebraMap L A) (H j) *
      matrixWord L I p (step j) (graph j) (perm j) A (g (source j)) *
      (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹) := by
  funext j
  dsimp only [polynomial]
  simp only [inner_base,map_mul,map_inv]
  group

end Feit.TypeAFramePolynomialConjugationR9
