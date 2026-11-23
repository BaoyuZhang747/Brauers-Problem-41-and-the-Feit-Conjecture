import Feit.OddDOriginalPrescribedPrimeThetaR58
import Feit.CenteredInvertibleCentralizerR3
import Feit.CenteredDatumFrobeniusR3
import Feit.LinearCoefficientAutomorphismsR3
import Feit.TraceAdditiveCharacterTransportR2
import Feit.MatrixFrobeniusCayleyR2
import Feit.CayleyConjugationR2

/-! The original odd-chain matrix corrections for field and graph generators.
The field correction D is a Gram transporter, not generally an isometry.
The corrected action is Ad(D) AFTER the actual prime coefficient map.
The chosen-chain sign J is an isometry of determinant minus one. Both preserve
the SAME positive orthogonal subgroup and the SAME arbitrary prescribed psi.
Actual prime/graph Spin squares, the central ambiguity of the Spin cover and
the full finite-N actor remain separate original attachments. -/

noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalCanonicalMatrixGeneratorsR67

open CenteredJordanSumR2 CenteredBlockScalarCentralizerR3
open CenteredInvertibleCentralizerR3 OddDOriginalOrthogonalOddChainsR58
open WeightedReversalHermitianR2 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 AllCharacteristicCayleyR2

variable {S F : Type*} [Fintype S] [DecidableEq S] [Field F]
  (lengths : S → ℕ)

private theorem scalar_gram (a : S → F) (c : S → Fˣ) :
    (scalarUnit lengths c).val.transpose * gram lengths a *
      (scalarUnit lengths c).val =
        gram lengths (fun s => a s * (c s : F) ^ 2) := by
  ext i j
  by_cases hij : CenteredStringHermitianR2.reversal lengths i = j
  · subst j
    simp [scalarUnit_val, blockScalar_eq_diagonal, gram, formMatrix,
      Matrix.diagonal_mul, Matrix.mul_diagonal, coefficient, reversalMatrix,
      PEquiv.toMatrix_apply, CenteredStringHermitianR2.reversal]
    <;> ring
  · simp [scalarUnit_val, blockScalar_eq_diagonal, gram, formMatrix,
      Matrix.diagonal_mul, Matrix.mul_diagonal, coefficient, reversalMatrix,
      PEquiv.toMatrix_apply, hij]

private theorem gram_coefficients (a : S → F) (sigma : F ≃+* F) :
    (gram lengths a).map sigma = gram lengths (fun s => sigma (a s)) := by
  ext i j
  by_cases hij : CenteredStringHermitianR2.reversal lengths i = j
  · simp [gram, formMatrix, Matrix.diagonal_mul, coefficient,
      reversalMatrix, PEquiv.toMatrix_apply, hij]
  · simp [gram, formMatrix, Matrix.diagonal_mul, coefficient,
      reversalMatrix, PEquiv.toMatrix_apply, hij]

private def correctedAmbient (c : S → Fˣ) (sigma : F ≃+* F) :
    MulAut (ChainMatrix (F := F) lengths)ˣ :=
  (MatrixGraphFrobeniusR3.coefficients sigma).trans (MulAut.conj (scalarUnit lengths c))

private theorem correctedAmbient_val (c : S → Fˣ) (sigma : F ≃+* F)
    (u : (ChainMatrix (F := F) lengths)ˣ) :
    (correctedAmbient lengths c sigma u).val =
      (scalarUnit lengths c).val * u.val.map sigma * (scalarUnit lengths c).inv := rfl

private theorem scalar_conjugate_filtration (c : S → Fˣ)
    (u : (ChainMatrix (F := F) lengths)ˣ)
    (hu : u ∈ unitSubgroup F (weights lengths) 1 (by decide)) :
    scalarUnit lengths c * u * (scalarUnit lengths c)⁻¹ ∈
      unitSubgroup F (weights lengths) 1 (by decide) := by
  rw [mem_unitSubgroup] at hu ⊢
  have hD : (scalarUnit lengths c).val ∈ filtration F (weights lengths) 0 :=
    grade_le_filtration (weights lengths) 0 0 (by decide)
      (blockScalar_mem_grade lengths (fun s => (c s : F)))
  have hDi : (scalarUnit lengths c).inv ∈ filtration F (weights lengths) 0 :=
    grade_le_filtration (weights lengths) 0 0 (by decide)
      (blockScalar_mem_grade lengths (fun s => (((c s)⁻¹ : Fˣ) : F)))
  have he : (scalarUnit lengths c).val * u.val * (scalarUnit lengths c).inv - 1 =
      (scalarUnit lengths c).val * (u.val - 1) * (scalarUnit lengths c).inv := by
    simp only [mul_sub, sub_mul, mul_one, Units.val_inv]
  change (scalarUnit lengths c).val * u.val * (scalarUnit lengths c).inv - 1 ∈ _
  rw [he]
  exact mul_mem_filtration (weights lengths) 1 0 _ _
    (mul_mem_filtration (weights lengths) 0 1 _ _ hD hu) hDi

private theorem corrected_positive (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (c : S → Fˣ) (sigma : F ≃+* F)
    (hgram : (scalarUnit lengths c).val.transpose * gram lengths a *
      (scalarUnit lengths c).val = (gram lengths a).map sigma)
    (u : positiveOrthogonal lengths a ha hodd) :
    correctedAmbient lengths c sigma u.val ∈ positiveOrthogonal lengths a ha hodd := by
  refine ⟨?_, ?_⟩
  · apply (orthogonal_iff_gram lengths a ha hodd _).mpr
    have hu := (orthogonal_iff_gram lengths a ha hodd u.val).mp u.property.1
    have hmap : (u.val.val.map sigma).transpose * (gram lengths a).map sigma *
        u.val.val.map sigma = (gram lengths a).map sigma := by
      simpa only [Matrix.map_mul, Matrix.transpose_map] using
        congrArg (fun A : ChainMatrix (F := F) lengths => A.map sigma) hu
    rw [correctedAmbient_val]
    calc
      _ = (scalarUnit lengths c).inv.transpose *
          ((u.val.val.map sigma).transpose *
            ((scalarUnit lengths c).val.transpose * gram lengths a *
              (scalarUnit lengths c).val) * u.val.val.map sigma) *
          (scalarUnit lengths c).inv := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = (scalarUnit lengths c).inv.transpose * (gram lengths a).map sigma *
          (scalarUnit lengths c).inv := by rw [hgram, hmap]
      _ = gram lengths a := by
        rw [← hgram]
        calc
          _ = ((scalarUnit lengths c).val * (scalarUnit lengths c).inv).transpose *
              gram lengths a * ((scalarUnit lengths c).val * (scalarUnit lengths c).inv) := by
                simp only [Matrix.transpose_mul, mul_assoc]
          _ = gram lengths a := by rw [Units.val_inv]; simp
  · exact scalar_conjugate_filtration lengths c
      (MatrixGraphFrobeniusR3.coefficients sigma u.val)
      ((LinearCoefficientAutomorphismsR3.coefficients_mem_iff sigma
        (weights lengths) 1 (by decide) u.val).mpr u.property.2)

private def finiteRestriction {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) (alpha : MulAut G) (hU : ∀ u : U, alpha u.val ∈ U) : MulAut U :=
  let f : U →* U := (alpha.toMonoidHom.comp U.subtype).codRestrict U hU
  have hi : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (alpha.injective (congrArg Subtype.val hxy))
  MulEquiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩

private theorem finiteRestriction_val {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) (alpha : MulAut G) (hU : ∀ u : U, alpha u.val ∈ U) (u : U) :
    (finiteRestriction U alpha hU u).val = alpha u.val := rfl

private theorem scalar_fixes_shift (c : S → Fˣ) :
    (scalarUnit lengths c).val * shiftOperator lengths F * (scalarUnit lengths c).inv =
      shiftOperator lengths F := by
  have hc : (scalarUnit lengths c).val * shiftOperator lengths F =
      shiftOperator lengths F * (scalarUnit lengths c).val := by
    simpa only [scalarUnit_val] using
      (blockScalar_commutes lengths (fun s => (c s : F))).symm
  rw [hc, mul_assoc, Units.val_inv, mul_one]

private theorem half_sum (htwo : (2 : F) ≠ 0) : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
  field_simp [htwo]
  <;> ring

private theorem corrected_trace (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (a : S → F) (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (c : S → Fˣ) (sigma : F ≃ₐ[ZMod p] F)
    (u : positiveOrthogonal lengths a ha hodd) :
    Matrix.trace (shiftOperator lengths F *
      cayley (2 : F)⁻¹ (2 : F)⁻¹
        (correctedAmbient lengths c sigma.toRingEquiv u.val).val) =
      sigma (Matrix.trace (shiftOperator lengths F *
        cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val)) := by
  have hu : IsNilpotent (u.val.val - 1) :=
    isNilpotent_of_positive_filtration (weights lengths) 1 (by decide)
      (u.val.val - 1) u.property.2
  have hcoeff := MatrixFrobeniusCayleyR2.coefficient_cayley sigma.toRingHom
    (2 : F)⁻¹ (2 : F)⁻¹ (half_sum htwo) u.val.val hu
  have hshift := CenteredDatumFrobeniusR3.coefficients_shiftOperator
    sigma.toRingEquiv lengths
  have htrace := TraceAdditiveCharacterTransportR2.matrixPairing_coefficients p F sigma
    (shiftOperator lengths F) (cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val)
  have hconj := TraceAdditiveCharacterTransportR2.matrixPairing_conjugate F
    (scalarUnit lengths c) (shiftOperator lengths F)
    ((cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val).map sigma)
  have hfix : (scalarUnit lengths c).val * shiftOperator lengths F *
      (((scalarUnit lengths c)⁻¹ : (ChainMatrix (F := F) lengths)ˣ) : ChainMatrix (F := F) lengths) =
        shiftOperator lengths F := by
    change (scalarUnit lengths c).val * shiftOperator lengths F *
      (scalarUnit lengths c).inv = shiftOperator lengths F
    exact scalar_fixes_shift lengths c
  rw [hfix] at hconj
  change Matrix.trace (_ * _) = Matrix.trace (_ * _) at hconj
  change Matrix.trace (_ * _) = sigma (Matrix.trace (_ * _)) at htrace
  change (shiftOperator lengths F).map sigma = shiftOperator lengths F at hshift
  rw [hshift] at htrace
  rw [correctedAmbient_val]
  have hcayley : cayley (2 : F)⁻¹ (2 : F)⁻¹
      ((scalarUnit lengths c).val * (u.val.val.map sigma) * (scalarUnit lengths c).inv) =
      (scalarUnit lengths c).val * cayley (2 : F)⁻¹ (2 : F)⁻¹ (u.val.val.map sigma) *
        (scalarUnit lengths c).inv :=
    cayley_conjugate (scalarUnit lengths c) _ _ (half_sum htwo) (u.val.val.map sigma)
      (MatrixFrobeniusCayleyR2.coefficient_unipotent sigma.toRingHom _ hu)
  have he : cayley (2 : F)⁻¹ (2 : F)⁻¹ (u.val.val.map sigma) =
      (cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val).map sigma := by
    have hmap (M : ChainMatrix (F := F) lengths) :
        sigma.toRingHom.mapMatrix M = M.map sigma := by rfl
    simpa only [map_inv₀, map_ofNat, hmap] using hcoeff.symm
  rw [he] at hcayley
  exact (congrArg (fun M => Matrix.trace (shiftOperator lengths F * M)) hcayley).trans
    (hconj.trans htrace)

variable [Finite F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The actual positive prime coefficient automorphism of the rational field. -/
def primeCoefficient : F ≃ₐ[ZMod p] F :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F

@[simp] theorem primeCoefficient_apply (x : F) : primeCoefficient (F := F) p x = x ^ p := by
  simp only [primeCoefficient, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

/-- Whole-chain coefficients of the literal field correction. -/
def primeScalars (a : S → F) (ha : ∀ s, a s ≠ 0) : S → Fˣ :=
  fun s => (Units.mk0 (a s) (ha s)) ^ ((p - 1) / 2)

def primeCorrection (a : S → F) (ha : ∀ s, a s ≠ 0) :
    (ChainMatrix (F := F) lengths)ˣ := scalarUnit lengths (primeScalars p a ha)

theorem primeCorrection_val (a : S → F) (ha : ∀ s, a s ≠ 0) :
    (primeCorrection lengths p a ha).val =
      Matrix.diagonal (fun i : Index lengths => a i.1 ^ ((p - 1) / 2)) := by
  simp only [primeCorrection, scalarUnit_val, blockScalar_eq_diagonal,
    primeScalars, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- D transports Gram(a) to its actual prime coefficient image. -/
theorem primeCorrection_gram (hp : Odd p) (a : S → F) (ha : ∀ s, a s ≠ 0) :
    (primeCorrection lengths p a ha).val.transpose * gram lengths a *
      (primeCorrection lengths p a ha).val =
        (gram lengths a).map (primeCoefficient (F := F) p) := by
  rw [primeCorrection, scalar_gram]
  change gram lengths (fun s => a s * (primeScalars p a ha s : F) ^ 2) =
    (gram lengths a).map (primeCoefficient (F := F) p).toRingEquiv
  rw [gram_coefficients lengths a (primeCoefficient (F := F) p).toRingEquiv]
  congr 1
  funext s
  have hexp : (p - 1) / 2 * 2 + 1 = p := by
    rcases hp with ⟨k, hk⟩
    omega
  change a s * (a s ^ ((p - 1) / 2)) ^ 2 = primeCoefficient (F := F) p (a s)
  rw [primeCoefficient_apply]
  calc
    _ = a s ^ ((p - 1) / 2 * 2 + 1) := by
      rw [pow_succ (a s) (((p - 1) / 2) * 2), pow_mul (a s) ((p - 1) / 2) 2]
      ring
    _ = a s ^ p := by rw [hexp]

/-- Corrected field action on the SAME positive orthogonal subgroup. -/
def primeAction (hp : Odd p) (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) : MulAut (positiveOrthogonal lengths a ha hodd) :=
  finiteRestriction _ (correctedAmbient lengths (primeScalars p a ha)
    (primeCoefficient (F := F) p).toRingEquiv)
    (corrected_positive lengths a ha hodd _ _ (primeCorrection_gram lengths p hp a ha))

theorem primeAction_val (hp : Odd p) (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (u : positiveOrthogonal lengths a ha hodd) :
    (primeAction lengths p hp a ha hodd u).val.val =
      (primeCorrection lengths p a ha).val *
        u.val.val.map (primeCoefficient (F := F) p) * (primeCorrection lengths p a ha).inv := rfl

theorem primeAction_trace (hp : Odd p) (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0)
    (u : positiveOrthogonal lengths a ha hodd) :
    Matrix.trace (shiftOperator lengths F * cayley (2 : F)⁻¹ (2 : F)⁻¹
      (primeAction lengths p hp a ha hodd u).val.val) =
        primeCoefficient (F := F) p (Matrix.trace (shiftOperator lengths F *
          cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val)) :=
  corrected_trace lengths p a ha hodd htwo (primeScalars p a ha) (primeCoefficient p) u

theorem primeAction_primeTrace (hp : Odd p) (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0)
    (u : positiveOrthogonal lengths a ha hodd) :
    Algebra.trace (ZMod p) F (Matrix.trace (shiftOperator lengths F *
      cayley (2 : F)⁻¹ (2 : F)⁻¹ (primeAction lengths p hp a ha hodd u).val.val)) =
        Algebra.trace (ZMod p) F (Matrix.trace (shiftOperator lengths F *
          cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val)) := by
  rw [primeAction_trace lengths p hp a ha hodd htwo u, Algebra.trace_eq_of_algEquiv]

theorem primeAction_theta (hp : Odd p) (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0) (psi : AddChar (ZMod p) ℂ)
    (u : positiveOrthogonal lengths a ha hodd) :
    OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd
      (primeAction lengths p hp a ha hodd u) =
        OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd u := by
  apply Units.ext
  rw [OddDOriginalPrescribedPrimeThetaR58.theta_apply p lengths a psi ha hodd htwo,
    OddDOriginalPrescribedPrimeThetaR58.theta_apply p lengths a psi ha hodd htwo,
    primeAction_primeTrace lengths p hp a ha hodd htwo u]

/-- A single original odd chain is negated, with every other chain unchanged. -/
def signScalars (s0 : S) : S → Fˣ := fun s => if s = s0 then -1 else 1

def graphCorrection (s0 : S) : (ChainMatrix (F := F) lengths)ˣ :=
  scalarUnit lengths (signScalars (F := F) s0)

theorem graphCorrection_val (s0 : S) :
    (graphCorrection (F := F) lengths s0).val =
      Matrix.diagonal (fun i : Index lengths => if i.1 = s0 then -1 else 1) := by
  simp only [graphCorrection, scalarUnit_val, blockScalar_eq_diagonal]
  congr 1
  funext i
  by_cases hi : i.1 = s0 <;> simp [signScalars, hi]

theorem graphCorrection_gram (a : S → F) (s0 : S) :
    (graphCorrection (F := F) lengths s0).val.transpose * gram lengths a *
      (graphCorrection (F := F) lengths s0).val = gram lengths a := by
  rw [graphCorrection, scalar_gram]
  congr 1
  funext s
  by_cases hs : s = s0 <;> simp [signScalars, hs]

theorem graphCorrection_det (hodd : ∀ s, Odd (lengths s)) (s0 : S) :
    (graphCorrection (F := F) lengths s0).val.det = -1 := by
  rw [graphCorrection, det_scalarUnit]
  calc
    _ = (signScalars (F := F) s0 s0 : F) ^ lengths s0 := by
      apply Finset.prod_eq_single s0
      · intro s _ hs
        simp [signScalars, hs]
      · simp
    _ = -1 := by simpa [signScalars] using (hodd s0).neg_one_pow (α := F)

def graphAction (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (s0 : S) : MulAut (positiveOrthogonal lengths a ha hodd) :=
  finiteRestriction _ (correctedAmbient lengths (signScalars (F := F) s0) (RingEquiv.refl F))
    (corrected_positive lengths a ha hodd _ _ (by
      simpa only [graphCorrection, RingEquiv.coe_refl, Matrix.map_id] using
        graphCorrection_gram lengths a s0))

theorem graphAction_val (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (s0 : S) (u : positiveOrthogonal lengths a ha hodd) :
    (graphAction lengths a ha hodd s0 u).val.val =
      (graphCorrection (F := F) lengths s0).val * u.val.val *
        (graphCorrection (F := F) lengths s0).inv := by
  change _ * u.val.val.map (RingEquiv.refl F) * _ = _
  rw [RingEquiv.coe_refl, Matrix.map_id] <;> rfl

include p in
theorem graphAction_trace (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0)
    (s0 : S) (u : positiveOrthogonal lengths a ha hodd) :
    Matrix.trace (shiftOperator lengths F * cayley (2 : F)⁻¹ (2 : F)⁻¹
      (graphAction lengths a ha hodd s0 u).val.val) =
        Matrix.trace (shiftOperator lengths F * cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val) :=
  corrected_trace lengths p a ha hodd htwo (signScalars s0) (AlgEquiv.refl : F ≃ₐ[ZMod p] F) u

theorem graphAction_primeTrace (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0)
    (s0 : S) (u : positiveOrthogonal lengths a ha hodd) :
    Algebra.trace (ZMod p) F (Matrix.trace (shiftOperator lengths F *
      cayley (2 : F)⁻¹ (2 : F)⁻¹ (graphAction lengths a ha hodd s0 u).val.val)) =
        Algebra.trace (ZMod p) F (Matrix.trace (shiftOperator lengths F *
          cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val)) := by
  rw [graphAction_trace lengths p a ha hodd htwo s0 u]

theorem graphAction_theta (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) (htwo : (2 : F) ≠ 0) (psi : AddChar (ZMod p) ℂ)
    (s0 : S) (u : positiveOrthogonal lengths a ha hodd) :
    OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd
      (graphAction lengths a ha hodd s0 u) =
        OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd u := by
  apply Units.ext
  rw [OddDOriginalPrescribedPrimeThetaR58.theta_apply p lengths a psi ha hodd htwo,
    OddDOriginalPrescribedPrimeThetaR58.theta_apply p lengths a psi ha hodd htwo,
    graphAction_primeTrace lengths p a ha hodd htwo s0 u]

end Feit.OddDOriginalCanonicalMatrixGeneratorsR67
