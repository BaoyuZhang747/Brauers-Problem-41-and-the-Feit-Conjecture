import Feit.TraceAdditiveCharacterTransportR2
import Feit.CenteredUnitaryTraceFormR2

/-! Transport of the additive character of an already descended F-valued trace.
The matrix trace equations refer to the genuine embedding F → K. Equality or
covariance in F is derived by injectivity, and the only field trace in the
character is F → ZMod p. In particular no trace K → F is inserted.
The final wrappers use the actual signed centered-string unitary functional. -/

noncomputable section
namespace Feit.DescendedTraceCharacterTransportR2
open FiniteAdditiveCharacterFieldR2 TraceAdditiveCharacterTransportR2

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
  (K : Type*) [Field K] [Algebra F K]
  {n : Type*} [Fintype n]

/-- Simultaneous coefficient automorphisms preserve the character of a descended trace.
The commutative field diagram is an actual equation of the supplied maps. -/
theorem descended_coefficients (σ : F ≃ₐ[ZMod p] F) (τ : K ≃+* K)
    (hστ : ∀ a, τ (algebraMap F K a) = algebraMap F K (σ a))
    (D X : Matrix n n K) (b b' : F)
    (hb : algebraMap F K b = Matrix.trace (D * X))
    (hb' : algebraMap F K b' = Matrix.trace (D.map τ * X.map τ)) :
    traceCharacter p F b' = traceCharacter p F b := by
  have he : b' = σ b := by
    apply (algebraMap F K).injective
    rw [hb', ← Matrix.map_mul, ← AddMonoidHom.map_trace, ← hb, hστ]
  rw [he, traceCharacter_algEquiv]

/-- Conjugation is handled before descent, using the unchanged F-valued trace. -/
theorem descended_conjugate [DecidableEq n] (g : (Matrix n n K)ˣ)
    (D X : Matrix n n K) (b b' : F)
    (hb : algebraMap F K b = Matrix.trace (D * X))
    (hb' : algebraMap F K b' = Matrix.trace
      (((g : Matrix n n K) * D * (↑(g⁻¹) : Matrix n n K)) *
        ((g : Matrix n n K) * X * (↑(g⁻¹) : Matrix n n K)))) :
    traceCharacter p F b' = traceCharacter p F b := by
  have he : b' = b := by
    apply (algebraMap F K).injective
    rw [hb, hb']
    exact matrixPairing_conjugate K g D X
  rw [he]

/-- Graph followed by conjugation retains the descended value in every characteristic. -/
theorem descended_graph_conjugate [DecidableEq n] (g : (Matrix n n K)ˣ)
    (D X : Matrix n n K) (b b' : F)
    (hb : algebraMap F K b = Matrix.trace (D * X))
    (hb' : algebraMap F K b' = Matrix.trace
      (((g : Matrix n n K) * (-D.transpose) * (↑(g⁻¹) : Matrix n n K)) *
        ((g : Matrix n n K) * (-X.transpose) * (↑(g⁻¹) : Matrix n n K)))) :
    traceCharacter p F b' = traceCharacter p F b := by
  have he : b' = b := by
    apply (algebraMap F K).injective
    rw [hb, hb']
    exact (matrixPairing_conjugate K g (-D.transpose) (-X.transpose)).trans
      (matrixPairing_graph K D X)
  rw [he]

/-- Every coefficient automorphism fixes the literal zero-one lowering matrix. -/
theorem shiftOperator_coefficients {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (τ : K ≃+* K) :
    (CenteredJordanSumR2.shiftOperator lengths K).map τ =
      CenteredJordanSumR2.shiftOperator lengths K := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    simp [Matrix.map_apply, CenteredJordanSumR2.shiftOperator,
      JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
      Matrix.blockDiagonal'_apply]
  · simp [Matrix.map_apply, CenteredJordanSumR2.shiftOperator,
      Matrix.blockDiagonal'_apply, hst]

section Unitary
variable [Finite F] (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
open CenteredUnitaryTraceFormR2

/-- Actual unitary degree-two trace character under compatible coefficient maps.
The coordinate transformation is explicit; the zero-one lowering operator is proved fixed. -/
theorem unitary_coefficients (σ : F ≃ₐ[ZMod p] F) (τ : K ≃+* K)
    (hστ : ∀ a, τ (algebraMap F K a) = algebraMap F K (σ a))
    (X Y : rationalGrade F K hquad lengths 2)
    (hY : Y.val.val = X.val.val.map τ) :
    traceCharacter p F (traceAgainstShift F K hquad lengths Y) =
      traceCharacter p F (traceAgainstShift F K hquad lengths X) := by
  apply descended_coefficients p F K σ τ hστ
    (CenteredJordanSumR2.shiftOperator lengths K) X.val.val
  · exact algebraMap_traceAgainstShift F K hquad lengths X
  · rw [algebraMap_traceAgainstShift, hY, shiftOperator_coefficients K lengths τ]

/-- Actual stabilizer conjugation on unitary coordinates preserves the same character. -/
theorem unitary_conjugate
    (g : (Matrix (Σ s, Fin (lengths s)) (Σ s, Fin (lengths s)) K)ˣ)
    (hD : (g : Matrix _ _ K) * CenteredJordanSumR2.shiftOperator lengths K *
      (↑(g⁻¹) : Matrix _ _ K) = CenteredJordanSumR2.shiftOperator lengths K)
    (X Y : rationalGrade F K hquad lengths 2)
    (hY : Y.val.val = (g : Matrix _ _ K) * X.val.val * (↑(g⁻¹) : Matrix _ _ K)) :
    traceCharacter p F (traceAgainstShift F K hquad lengths Y) =
      traceCharacter p F (traceAgainstShift F K hquad lengths X) := by
  apply descended_conjugate p F K g (CenteredJordanSumR2.shiftOperator lengths K) X.val.val
  · exact algebraMap_traceAgainstShift F K hquad lengths X
  · rw [algebraMap_traceAgainstShift, hY, hD]

/-- The actual graph transformation, with a conjugator fixing the transformed D,
preserves the unitary trace character; characteristic two is not excluded. -/
theorem unitary_graph_conjugate
    (g : (Matrix (Σ s, Fin (lengths s)) (Σ s, Fin (lengths s)) K)ˣ)
    (hD : (g : Matrix _ _ K) * (-(CenteredJordanSumR2.shiftOperator lengths K).transpose) *
      (↑(g⁻¹) : Matrix _ _ K) = CenteredJordanSumR2.shiftOperator lengths K)
    (X Y : rationalGrade F K hquad lengths 2)
    (hY : Y.val.val = (g : Matrix _ _ K) * (-X.val.val.transpose) *
      (↑(g⁻¹) : Matrix _ _ K)) :
    traceCharacter p F (traceAgainstShift F K hquad lengths Y) =
      traceCharacter p F (traceAgainstShift F K hquad lengths X) := by
  apply descended_graph_conjugate p F K g
    (CenteredJordanSumR2.shiftOperator lengths K) X.val.val
  · exact algebraMap_traceAgainstShift F K hquad lengths X
  · rw [algebraMap_traceAgainstShift, hY, hD]

end Unitary
end Feit.DescendedTraceCharacterTransportR2
