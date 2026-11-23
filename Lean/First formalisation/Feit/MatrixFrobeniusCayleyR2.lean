import Feit.CayleyInverseTransportR2
import Feit.StarCayleyR2
import Mathlib.Data.Matrix.Basic

/-! Literal matrix Frobenius covariance of the all-characteristic Cayley
maps. The coefficient map is an arbitrary ring endomorphism. Its square is
required to fix only delta, never all matrix entries. In particular this
does not model algebraic-closure Frobenius as an involution. -/

noncomputable section
namespace Feit.MatrixFrobeniusCayleyR2
open AllCharacteristicCayleyR2

variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

theorem map_smul (σ : K →+* K) (δ : K) (u : Matrix n n K) :
    σ.mapMatrix (δ • u) = σ δ • σ.mapMatrix u := by
  ext i j
  exact map_mul σ δ (u i j)

theorem coefficient_unipotent (σ : K →+* K) (u : Matrix n n K)
    (hu : IsNilpotent (u - 1)) : IsNilpotent (σ.mapMatrix u - 1) := by
  simpa only [map_sub, map_one] using hu.map σ.mapMatrix

/-- Coefficient transport changes the actual Cayley parameters with the matrix. -/
theorem coefficient_cayley (σ : K →+* K) (δ ε : K) (hsum : δ + ε = 1)
    (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    σ.mapMatrix (cayley δ ε u) = cayley (σ δ) (σ ε) (σ.mapMatrix u) := by
  rw [cayley, map_mul, CayleyInverseTransportR2.map_inverse_of_isUnit σ.mapMatrix _
    (cayley_denominator_isUnit δ ε hsum u hu)]
  simp only [map_sub, map_one, map_add, map_smul, cayley]

theorem transpose_isUnit (u : Matrix n n K) (hu : IsUnit u) : IsUnit u.transpose := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨⟨(v : Matrix n n K).transpose, (↑v⁻¹ : Matrix n n K).transpose, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

theorem transpose_inverse (u : Matrix n n K) (hu : IsUnit u) :
    (Ring.inverse u).transpose = Ring.inverse u.transpose := by
  have he : (Ring.inverse u).transpose * u.transpose = 1 := by
    rw [← Matrix.transpose_mul, Ring.mul_inverse_cancel u hu, Matrix.transpose_one]
  simpa only [one_mul] using
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 u.transpose (transpose_isUnit u hu)).mpr he

theorem transpose_unipotent (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    IsNilpotent (u.transpose - 1) := by
  obtain ⟨r, hr⟩ := hu
  refine ⟨r, ?_⟩
  have he := congrArg Matrix.transpose hr
  simpa only [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_zero] using he

/-- Transposition reverses the product; polynomial commutation restores
the literal order in the Cayley formula. -/
theorem transpose_cayley (δ ε : K) (hsum : δ + ε = 1)
    (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    (cayley δ ε u).transpose = cayley δ ε u.transpose := by
  have hd := cayley_denominator_isUnit δ ε hsum u hu
  have hdT := cayley_denominator_isUnit δ ε hsum u.transpose (transpose_unipotent u hu)
  have hc := StarCayleyR2.cayley_denominator_commutes δ ε u.transpose
  rw [cayley, Matrix.transpose_mul, transpose_inverse _ hd]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one]
  exact (commute_inverse hc hdT).symm.eq

/-- Entrywise coefficient Frobenius followed by transpose; it need not square to identity. -/
def antiTranspose (σ : K →+* K) (u : Matrix n n K) : Matrix n n K :=
  (σ.mapMatrix u).transpose

/-- The literal algebraic unitary Frobenius formula on actual matrices. -/
def groupFrobenius (σ : K →+* K) (u : Matrix n n K) : Matrix n n K :=
  Ring.inverse (antiTranspose σ u)

/-- The literal Lie algebra Frobenius formula. -/
def lieFrobenius (σ : K →+* K) (x : Matrix n n K) : Matrix n n K :=
  -antiTranspose σ x

theorem antiTranspose_unipotent (σ : K →+* K) (u : Matrix n n K)
    (hu : IsNilpotent (u - 1)) : IsNilpotent (antiTranspose σ u - 1) :=
  transpose_unipotent (σ.mapMatrix u) (coefficient_unipotent σ u hu)

theorem groupFrobenius_unipotent (σ : K →+* K) (u : Matrix n n K)
    (hu : IsNilpotent (u - 1)) : IsNilpotent (groupFrobenius σ u - 1) :=
  CayleyInverseTransportR2.inverse_unipotent _ (antiTranspose_unipotent σ u hu)

theorem lieFrobenius_nilpotent (σ : K →+* K) (x : Matrix n n K)
    (hx : IsNilpotent x) : IsNilpotent (lieFrobenius σ x) := by
  apply IsNilpotent.neg
  obtain ⟨r, hr⟩ := hx.map σ.mapMatrix
  refine ⟨r, ?_⟩
  have he := congrArg Matrix.transpose hr
  simpa only [antiTranspose, Matrix.transpose_pow, Matrix.transpose_zero] using he

theorem antiTranspose_cayley (σ : K →+* K) (δ ε : K) (hsum : δ + ε = 1)
    (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    antiTranspose σ (cayley δ ε u) = cayley (σ δ) (σ ε) (antiTranspose σ u) := by
  unfold antiTranspose
  rw [coefficient_cayley σ δ ε hsum u hu]
  apply transpose_cayley
  · rw [← map_add, hsum, map_one]
  · exact coefficient_unipotent σ u hu

/-- The displayed intermediate inverse identity, with its actual denominator.
It holds for arbitrary coefficient maps; only the trace-one parameter relation is needed. -/
theorem cayley_groupFrobenius_formula (σ : K →+* K) (δ : K)
    (hsum : δ + σ δ = 1) (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    cayley δ (σ δ) (groupFrobenius σ u) =
      -(antiTranspose σ u - 1) *
        Ring.inverse (δ • (1 : Matrix n n K) + σ δ • antiTranspose σ u) := by
  rw [groupFrobenius, CayleyInverseTransportR2.cayley_inverse δ (σ δ) hsum _
    (antiTranspose_unipotent σ u hu), cayley, neg_mul, add_comm (σ δ • antiTranspose σ u)]

/-- Actual algebraic unitary Frobenius covariance. The square condition is
on delta alone, so this applies to Frobenius over an algebraic closure. -/
theorem cayley_frobenius (σ : K →+* K) (δ : K)
    (hsum : δ + σ δ = 1) (hdelta : σ (σ δ) = δ)
    (u : Matrix n n K) (hu : IsNilpotent (u - 1)) :
    cayley δ (σ δ) (groupFrobenius σ u) = lieFrobenius σ (cayley δ (σ δ) u) := by
  change cayley δ (σ δ) (Ring.inverse (antiTranspose σ u)) =
    -antiTranspose σ (cayley δ (σ δ) u)
  rw [CayleyInverseTransportR2.cayley_inverse δ (σ δ) hsum _
    (antiTranspose_unipotent σ u hu), antiTranspose_cayley σ δ (σ δ) hsum u hu, hdelta]

/-- The same coefficient and transpose operations intertwine the inverse map. -/
theorem uncayley_frobenius (σ : K →+* K) (δ : K)
    (hsum : δ + σ δ = 1) (hdelta : σ (σ δ) = δ)
    (x : Matrix n n K) (hx : IsNilpotent x) :
    groupFrobenius σ (uncayley δ (σ δ) x) = uncayley δ (σ δ) (lieFrobenius σ x) := by
  have hu := uncayley_unipotent δ (σ δ) hsum x hx
  calc
    _ = uncayley δ (σ δ) (cayley δ (σ δ)
        (groupFrobenius σ (uncayley δ (σ δ) x))) :=
      (uncayley_cayley δ (σ δ) hsum _ (groupFrobenius_unipotent σ _ hu)).symm
    _ = uncayley δ (σ δ) (lieFrobenius σ (cayley δ (σ δ) (uncayley δ (σ δ) x))) := by
      rw [cayley_frobenius σ δ hsum hdelta _ hu]
    _ = _ := by rw [cayley_uncayley δ (σ δ) hsum x hx]

end Feit.MatrixFrobeniusCayleyR2
