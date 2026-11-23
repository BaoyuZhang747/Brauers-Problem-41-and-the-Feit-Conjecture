import Feit.SignedOppositionScalarsR3
import Feit.ScalarOppositionFrobeniusR3
import Feit.CenteredUnitaryKawanakaCoordinatesR3

/-! A constructed F-rational opposition for the exact signed Hermitian form.
Norm solutions are proved to exist. The map commutes with actual signed
Frobenius on the full ambient matrix space, including an algebraic closure;
it reverses grades, preserves the trace pairing and sends -D^t to D. -/

noncomputable section
namespace Feit.CenteredUnitaryOppositionR3
open QuadraticFiniteFieldTraceOneR2 SignedHermitianStringCoefficientsR2
open CenteredJordanSumR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open CenteredScalarOppositionR3 ScalarOppositionFrobeniusR3
open SignedOppositionScalarsR3 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryKawanakaCoordinatesR3 FiniteFieldFixedMatricesR3
open CenteredUnitaryCocharacterR3 MatrixWeightTracePairingR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def finiteOpposition : SourceMatrix K lengths ≃ₗ[K] SourceMatrix K lengths :=
  linearEquiv lengths (fun s => scale F K hquad (lengths s))

theorem finite_norm (i : Index lengths) :
    sigma F K hquad (scale F K hquad (lengths i.1) : K) *
      (scale F K hquad (lengths i.1) : K) =
        (CenteredStringHermitianR2.coefficients F K hquad lengths (reversal lengths i) ^ 2)⁻¹ := by
  rw [scale_norm]
  change _ = (entryCoefficient F K hquad (lengths i.1) i.2.rev ^ 2)⁻¹
  rw [entryCoefficient_sq]

theorem finiteOpposition_commutes (X : SourceMatrix K lengths) :
    finiteOpposition F K hquad lengths (-sourceAdjoint F K hquad lengths X) =
      -sourceAdjoint F K hquad lengths (finiteOpposition F K hquad lengths X) :=
  opposition_lieFrobenius lengths (fun s => scale F K hquad (lengths s))
    (CenteredStringHermitianR2.coefficients F K hquad lengths)
    (coefficients_ne_zero F K hquad lengths) (sigma F K hquad).toRingEquiv
    (finite_norm F K hquad lengths) X

theorem finiteOpposition_positive :
    finiteOpposition F K hquad lengths (-(shiftOperator lengths K).transpose) =
      shiftOperator lengths K :=
  opposition_positive_shift lengths (fun s => scale F K hquad (lengths s))

variable (L : Type*) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (e : K →ₐ[F] L)

def ambientScales (s : S) : Lˣ :=
  Units.map e.toRingHom.toMonoidHom (scale F K hquad (lengths s))

def ambientOpposition : SourceMatrix L lengths ≃ₗ[L] SourceMatrix L lengths :=
  linearEquiv lengths (ambientScales F K hquad lengths L e)

theorem ambient_norm (i : Index lengths) :
    qFrobeniusEquiv F L (ambientScales F K hquad lengths L e i.1 : L) *
      (ambientScales F K hquad lengths L e i.1 : L) =
        (e (CenteredStringHermitianR2.coefficients F K hquad lengths (reversal lengths i)) ^ 2)⁻¹ := by
  change qFrobeniusEquiv F L (e (scale F K hquad (lengths i.1) : K)) *
      e (scale F K hquad (lengths i.1) : K) = _
  rw [qFrobeniusEquiv_apply, ← map_pow]
  rw [← sigma_apply F K hquad]
  rw [← map_mul, finite_norm, map_inv₀, map_pow]

theorem ambientLieFrobenius_eq (X : SourceMatrix L lengths) :
    ambientLieFrobenius F K L hquad e lengths X =
      -signedAdjoint lengths (fun i => e (CenteredStringHermitianR2.coefficients F K hquad lengths i))
        (extendedCoefficients_ne_zero F K hquad lengths e.toRingHom) (qFrobeniusEquiv F L) X := by
  unfold ambientLieFrobenius TwistedMatrixCayleyR3.lieFrobenius
  rw [extendedHermitianUnit_eq_formUnit]
  simp only [MatrixFrobeniusCayleyR2.lieFrobenius, MatrixFrobeniusCayleyR2.antiTranspose,
    mul_neg, neg_mul]
  rfl

theorem ambientOpposition_commutes (X : SourceMatrix L lengths) :
    ambientOpposition F K hquad lengths L e (ambientLieFrobenius F K L hquad e lengths X) =
      ambientLieFrobenius F K L hquad e lengths (ambientOpposition F K hquad lengths L e X) := by
  rw [ambientLieFrobenius_eq, ambientLieFrobenius_eq]
  exact opposition_lieFrobenius lengths (ambientScales F K hquad lengths L e)
    (fun i => e (CenteredStringHermitianR2.coefficients F K hquad lengths i))
    (extendedCoefficients_ne_zero F K hquad lengths e.toRingHom) (qFrobeniusEquiv F L)
    (ambient_norm F K hquad lengths L e) X

theorem ambientOpposition_positive :
    ambientOpposition F K hquad lengths L e (-(shiftOperator lengths L).transpose) =
      shiftOperator lengths L := opposition_positive_shift lengths _

theorem ambientOpposition_grade (a : ℤ) (X : SourceMatrix L lengths)
    (hX : X ∈ grade L (weights lengths) a) :
    ambientOpposition F K hquad lengths L e X ∈ grade L (weights lengths) (-a) :=
  opposition_mem_grade lengths _ a X hX

theorem ambientOpposition_trace (X Y : SourceMatrix L lengths) :
    Matrix.trace (ambientOpposition F K hquad lengths L e X * ambientOpposition F K hquad lengths L e Y) =
      Matrix.trace (X * Y) := trace_pairing lengths _ X Y

theorem ambientOpposition_embedding (X : SourceMatrix K lengths) :
    ambientOpposition F K hquad lengths L e (X.map e) =
      (finiteOpposition F K hquad lengths X).map e := by
  ext i j
  change -e (scale F K hquad (lengths i.1) : K) * e (X j i) *
      (e (scale F K hquad (lengths j.1) : K))⁻¹ =
    e (-(scale F K hquad (lengths i.1) : K) * X j i *
      (scale F K hquad (lengths j.1) : K)⁻¹)
  simp only [map_mul, map_neg, map_inv₀]

end Feit.CenteredUnitaryOppositionR3
