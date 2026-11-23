import Feit.CenteredUnitaryCayleyR2
import Feit.CayleyInverseTransportR2

/-! Literal rational Frobenius equations and Cayley covariance for the
constructed signed Hermitian form over the quadratic finite field. This
does not assert that Frobenius is an involution on an algebraic closure. -/

noncomputable section
namespace Feit.StarCayleyCovarianceR2
open AllCharacteristicCayleyR2

variable {K A : Type*} [CommRing K] [StarRing K] [Ring A] [StarRing A]
  [Algebra K A] [StarModule K A]

theorem star_nilpotent (x : A) (hx : IsNilpotent x) : IsNilpotent (star x) := by
  obtain ⟨r, hr⟩ := hx
  exact ⟨r, by simpa only [star_pow, star_zero] using congrArg star hr⟩

theorem star_unipotent (u : A) (hu : IsNilpotent (u - 1)) :
    IsNilpotent (star u - 1) := by
  simpa only [star_sub, star_one] using star_nilpotent (u - 1) hu

/-- Star transports the parameters and reverses the product; the genuine
polynomial commutation restores the displayed Cayley order. -/
theorem star_cayley (δ ε : K) (hsum : δ + ε = 1)
    (u : A) (hu : IsNilpotent (u - 1)) :
    star (cayley δ ε u) = cayley (star δ) (star ε) (star u) := by
  have hs : star δ + star ε = 1 := by rw [← star_add, hsum, star_one]
  have hd := cayley_denominator_isUnit (star δ) (star ε) hs (star u) (star_unipotent u hu)
  rw [cayley, star_mul, ← Ring.inverse_star]
  simp only [star_add, star_smul, star_one, star_sub]
  exact (commute_inverse
    (StarCayleyR2.cayley_denominator_commutes (star δ) (star ε) (star u)) hd).symm.eq

theorem cayley_inverse_star (δ : K) (hsum : δ + star δ = 1)
    (u : A) (hu : IsNilpotent (u - 1)) :
    cayley δ (star δ) (Ring.inverse (star u)) = -star (cayley δ (star δ) u) := by
  rw [CayleyInverseTransportR2.cayley_inverse δ (star δ) hsum _ (star_unipotent u hu),
    star_cayley δ (star δ) hsum u hu, star_star]

theorem uncayley_inverse_star (δ : K) (hsum : δ + star δ = 1)
    (x : A) (hx : IsNilpotent x) :
    Ring.inverse (star (uncayley δ (star δ) x)) = uncayley δ (star δ) (-star x) := by
  have hu := uncayley_unipotent δ (star δ) hsum x hx
  calc
    _ = uncayley δ (star δ) (cayley δ (star δ)
        (Ring.inverse (star (uncayley δ (star δ) x)))) :=
      (uncayley_cayley δ (star δ) hsum _
        (CayleyInverseTransportR2.inverse_unipotent _ (star_unipotent _ hu))).symm
    _ = uncayley δ (star δ) (-star (cayley δ (star δ) (uncayley δ (star δ) x))) := by
      rw [cayley_inverse_star δ hsum _ hu]
    _ = _ := by rw [cayley_uncayley δ (star δ) hsum x hx]

end Feit.StarCayleyCovarianceR2

namespace Feit.CenteredUnitaryFrobeniusR2
open QuadraticFiniteFieldTraceOneR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open WeightedReversalHermitianR2 AllCharacteristicCayleyR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual unitary Frobenius formula for the signed form. -/
def groupFrobenius (u : SourceMatrix K lengths) : SourceMatrix K lengths :=
  Ring.inverse (sourceAdjoint F K hquad lengths u)

/-- The corresponding actual Lie Frobenius. -/
def lieFrobenius (x : SourceMatrix K lengths) : SourceMatrix K lengths :=
  -sourceAdjoint F K hquad lengths x

theorem groupFrobenius_formula (u : SourceMatrix K lengths) :
    groupFrobenius F K hquad lengths u =
      Ring.inverse ((hermitianForm F K hquad lengths)⁻¹ *
        (u.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths) := by
  rw [groupFrobenius, sourceAdjoint_formula]

theorem lieFrobenius_formula (x : SourceMatrix K lengths) :
    lieFrobenius F K hquad lengths x =
      -((hermitianForm F K hquad lengths)⁻¹ *
        (x.map (sigma F K hquad)).transpose * hermitianForm F K hquad lengths) := by
  rw [lieFrobenius, sourceAdjoint_formula]

/-- A fixed unit is exactly a genuine signed-H unitary matrix. -/
theorem groupFrobenius_fixed_iff (u : SourceMatrix K lengths) (hu : IsUnit u) :
    groupFrobenius F K hquad lengths u = u ↔ IsHUnitary F K hquad lengths u := by
  let := matrixStarRing F K hquad lengths
  change Ring.inverse (star u) = u ↔ u ∈ unitary (SourceMatrix K lengths)
  rw [hu.mem_unitary_iff_star_mul_self]
  constructor
  · intro h
    calc
      star u * u = star u * Ring.inverse (star u) := congrArg (star u * ·) h.symm
      _ = 1 := Ring.mul_inverse_cancel _ hu.star
  · intro h
    have he : star u = Ring.inverse u := by
      simpa only [one_mul] using (Ring.eq_mul_inverse_iff_mul_eq (star u) 1 u hu).mpr h
    rw [he, Ring.inverse_inverse hu]

theorem lieFrobenius_fixed_iff (x : SourceMatrix K lengths) :
    lieFrobenius F K hquad lengths x = x ↔ IsHSkew F K hquad lengths x := by
  exact neg_eq_iff_eq_neg

theorem groupFrobenius_unipotent (u : SourceMatrix K lengths)
    (hu : IsNilpotent (u - 1)) :
    IsNilpotent (groupFrobenius F K hquad lengths u - 1) := by
  let := matrixStarRing F K hquad lengths
  exact CayleyInverseTransportR2.inverse_unipotent _
    (StarCayleyCovarianceR2.star_unipotent u hu)

theorem lieFrobenius_nilpotent (x : SourceMatrix K lengths) (hx : IsNilpotent x) :
    IsNilpotent (lieFrobenius F K hquad lengths x) := by
  let := matrixStarRing F K hquad lengths
  exact (StarCayleyCovarianceR2.star_nilpotent x hx).neg

/-- Covariance holds for every unipotent matrix, before restricting to
fixed points, for the exact same constructed delta and signed form. -/
theorem sourceCayley_frobenius (u : SourceMatrix K lengths)
    (hu : IsNilpotent (u - 1)) :
    sourceCayley F K hquad lengths (groupFrobenius F K hquad lengths u) =
      lieFrobenius F K hquad lengths (sourceCayley F K hquad lengths u) := by
  let := coefficientStarRing F K hquad
  let := matrixStarRing F K hquad lengths
  let : Star (SourceMatrix K lengths) := ⟨sourceAdjoint F K hquad lengths⟩
  let : StarModule K (SourceMatrix K lengths) :=
    ⟨adjoint_smul (sigma F K hquad) (reversal lengths)
      (coefficients F K hquad lengths) (reversal_involutive lengths)⟩
  exact StarCayleyCovarianceR2.cayley_inverse_star
    (delta F K hquad) (delta_add_sigma F K hquad) u hu

theorem sourceUncayley_frobenius (x : SourceMatrix K lengths) (hx : IsNilpotent x) :
    groupFrobenius F K hquad lengths (sourceUncayley F K hquad lengths x) =
      sourceUncayley F K hquad lengths (lieFrobenius F K hquad lengths x) := by
  let := coefficientStarRing F K hquad
  let := matrixStarRing F K hquad lengths
  let : Star (SourceMatrix K lengths) := ⟨sourceAdjoint F K hquad lengths⟩
  let : StarModule K (SourceMatrix K lengths) :=
    ⟨adjoint_smul (sigma F K hquad) (reversal lengths)
      (coefficients F K hquad lengths) (reversal_involutive lengths)⟩
  exact StarCayleyCovarianceR2.uncayley_inverse_star
    (delta F K hquad) (delta_add_sigma F K hquad) x hx

end Feit.CenteredUnitaryFrobeniusR2
