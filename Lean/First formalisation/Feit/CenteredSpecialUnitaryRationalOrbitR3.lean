import Feit.GradedMatrixDatumEmbeddingR3
import Feit.CenteredUnitaryTransvectionsR3
import Feit.CenteredCentralizerIndexR3

/-! Determinant-one rational transporters for the actual finite signed
unitary group. A genuine length-one block supplies a stabilizer element of
the inverse determinant. Its unchanged embedded action fixes the source
datum, so the corrected transporter belongs to the actual special unitary
subgroup. The literal unipotent staircase has the required length-one block. -/

noncomputable section
namespace Feit.CenteredSpecialUnitaryRationalOrbitR3
open CenteredJordanSumR2 GradedMatrixDatumActionR3 CenteredUnitaryDatumCorrectionR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryAmbientDeterminantR3
open CenteredUnitaryTransvectionsR3 CenteredUnitaryRationalOrbitR3
open FiniteFieldFixedMatricesR3 CenteredUnitaryDeterminantR3
open CenteredUnitaryScalarCentralizerR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)

include hl hp in
/-- Actual finite special-unitary descent, with the determinant correction
constructed in the actual finite source stabilizer. -/
theorem exists_specialUnitary_transporter (s₀ : S) (h₀ : lengths s₀ = 1)
    (target : Datum L (Index lengths))
    (htarget : datumFrobenius F K L hquad e lengths target = target)
    (horbit : target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) L)ˣ
      (sourceDatum L lengths)) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      unitEmbedding e.toRingHom n.val • sourceDatum L lengths = target := by
  obtain ⟨u, hu⟩ := exists_unitary_transporter F K L hquad e lengths hl hp target htarget horbit
  obtain ⟨c, hc⟩ := stabilizer_determinant_surjective F K hquad lengths hl hp s₀ h₀
    ((ambientDet F K hquad lengths u)⁻¹)
  have hc' : ambientDet F K hquad lengths c.val = (ambientDet F K hquad lengths u)⁻¹ := hc
  have hnker : ambientDet F K hquad lengths (u * c.val) = 1 := by
    rw [map_mul, hc', mul_inv_cancel]
  have hdet : (u * c.val).val.val.det = 1 :=
    congrArg (fun a : normOneUnits F K hquad => (a.val : K)) hnker
  let n : specialUnitarySubgroup F K hquad lengths := ⟨(u * c.val).val,
    (mem_specialUnitarySubgroup F K hquad lengths _).mpr
      ⟨(mem_unitarySubgroup F K hquad lengths _).mp (u * c.val).property, hdet⟩⟩
  refine ⟨n, ?_⟩
  have hcfix : c.val.val • sourceDatum K lengths = sourceDatum K lengths := c.property
  have hcfixL := GradedMatrixDatumEmbeddingR3.fixes_sourceDatum lengths e.toRingHom c.val.val hcfix
  change unitEmbedding e.toRingHom (u.val * c.val.val) • sourceDatum L lengths = target
  rw [map_mul, mul_smul, hcfixL, hu]

include hl hp in
theorem specialUnitary_transporter_iff_orbit (s₀ : S) (h₀ : lengths s₀ = 1)
    (target : Datum L (Index lengths))
    (htarget : datumFrobenius F K L hquad e lengths target = target) :
    (∃ n : specialUnitarySubgroup F K hquad lengths,
      unitEmbedding e.toRingHom n.val • sourceDatum L lengths = target) ↔
      target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) L)ˣ
        (sourceDatum L lengths) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨unitEmbedding e.toRingHom n.val, hn⟩
  · exact exists_specialUnitary_transporter F K L hquad e lengths hl hp s₀ h₀ target htarget

include hl hp in
omit [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] in
theorem exists_algebraicClosure_specialUnitary_transporter (s₀ : S) (h₀ : lengths s₀ = 1)
    (target : Datum (AlgebraicClosure F) (Index lengths))
    (htarget : datumFrobenius F K (AlgebraicClosure F) hquad
      (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths target = target)
    (horbit : target ∈ MulAction.orbit
      (Matrix (Index lengths) (Index lengths) (AlgebraicClosure F))ˣ
      (sourceDatum (AlgebraicClosure F) lengths)) :
    ∃ n : specialUnitarySubgroup F K hquad lengths,
      unitEmbedding (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad).toRingHom n.val •
        sourceDatum (AlgebraicClosure F) lengths = target :=
  exists_specialUnitary_transporter F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths hl hp s₀ h₀ target htarget horbit

omit [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    [Fintype S] [DecidableEq S] in
/-- For the literal descending lengths a,a-1,...,1, every rational datum
in the geometric source orbit is reached by an actual finite signed SU element. -/
theorem unipotent_specialUnitary_transporter (a : ℕ) (ha : 2 ≤ a)
    (target : Datum (AlgebraicClosure F) (Index (UniformStaircaseLengthsR2.lengths 1 a)))
    (htarget : datumFrobenius F K (AlgebraicClosure F) hquad
      (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad)
      (UniformStaircaseLengthsR2.lengths 1 a) target = target)
    (horbit : target ∈ MulAction.orbit
      (Matrix (Index (UniformStaircaseLengthsR2.lengths 1 a))
        (Index (UniformStaircaseLengthsR2.lengths 1 a)) (AlgebraicClosure F))ˣ
      (sourceDatum (AlgebraicClosure F) (UniformStaircaseLengthsR2.lengths 1 a))) :
    ∃ n : specialUnitarySubgroup F K hquad (UniformStaircaseLengthsR2.lengths 1 a),
      unitEmbedding (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad).toRingHom n.val •
        sourceDatum (AlgebraicClosure F) (UniformStaircaseLengthsR2.lengths 1 a) = target := by
  let s₀ : Fin a := ⟨a - 1, by omega⟩
  have h₀ : UniformStaircaseLengthsR2.lengths 1 a s₀ = 1 := by
    dsimp [UniformStaircaseLengthsR2.lengths, s₀]
    omega
  exact exists_algebraicClosure_specialUnitary_transporter F K hquad
    (UniformStaircaseLengthsR2.lengths 1 a)
    (CenteredCentralizerIndexR3.staircase_injective 1 a (by decide))
    (CenteredCentralizerIndexR3.staircase_positive 1 a (by decide)) s₀ h₀ target htarget horbit

end Feit.CenteredSpecialUnitaryRationalOrbitR3
