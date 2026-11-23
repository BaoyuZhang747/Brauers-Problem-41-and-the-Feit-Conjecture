import Feit.CenteredDatumFrobeniusR3
import Feit.CenteredScalarCoefficientMapR3
import Feit.LangFixedTransporterR3

/-! Rational transporter descent for the literal centered graded matrix
datum in the split case. Its actual stabilizer is proved to be the scalar
matrix torus, and scalar roots prove the required Lang surjectivity.
No stabilizer identification or Lang hypothesis remains at the endpoint.
The grading is the actual integer-projector family, not an assumed
algebraic cocharacter. -/

noncomputable section
namespace Feit.CenteredLinearLangDescentR3
open CenteredJordanSumR2 GradedMatrixDatumActionR3 CenteredUnitaryDatumCorrectionR3
open CenteredInvertibleCentralizerR3 CenteredScalarTorusLangR3 LangFixedTransporterR3

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)

include hl hp in
/-- The actual full matrix-group stabilizer is the proved block-scalar torus. -/
theorem source_stabilizer_eq_torus :
    MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths) =
      (scalarUnitHom (K := K) lengths).range := by
  ext u
  exact (mem_stabilizer_datum_iff K (Index lengths) (weights lengths)
    (shiftOperator lengths K) u).trans (mem_range_iff lengths hl hp u).symm

/-- This isomorphism retains exactly the same underlying matrix unit. -/
def torusStabilizerEquiv : torus K lengths ≃*
    MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths) :=
  MulEquiv.subgroupCongr (source_stabilizer_eq_torus K lengths hl hp).symm

@[simp] theorem torusStabilizerEquiv_val (u : torus K lengths) :
    (torusStabilizerEquiv K lengths hl hp u).val = u.val := rfl

variable [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Genuine ambient coefficient Frobenius on invertible matrices. -/
def matrixFrobenius (f : ℕ) :
    (Matrix (Index lengths) (Index lengths) K)ˣ ≃*
      (Matrix (Index lengths) (Index lengths) K)ˣ :=
  MatrixGraphFrobeniusR3.coefficients (iterateFrobeniusEquiv K p f)

/-- Genuine coefficient Frobenius on the actual integer-graded data. -/
def datumFrobenius (f : ℕ) : Datum K (Index lengths) ≃ Datum K (Index lengths) :=
  GradedMatrixDatumFrobeniusR3.coefficients (iterateFrobeniusEquiv K p f)

theorem frobenius_compatible (f : ℕ)
    (g : (Matrix (Index lengths) (Index lengths) K)ˣ) (d : Datum K (Index lengths)) :
    datumFrobenius K lengths p f (g • d) =
      matrixFrobenius K lengths p f g • datumFrobenius K lengths p f d :=
  GradedMatrixDatumFrobeniusR3.coefficients_smul (iterateFrobeniusEquiv K p f) g d

theorem sourceDatum_fixed (f : ℕ) :
    datumFrobenius K lengths p f (sourceDatum K lengths) = sourceDatum K lengths :=
  CenteredDatumFrobeniusR3.coefficients_sourceDatum (iterateFrobeniusEquiv K p f) lengths

/-- The stabilizer automorphism is induced from the actual ambient action. -/
def sourceStabilizerFrobenius (f : ℕ) :
    MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths) ≃*
      MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths) :=
  stabilizerAut (matrixFrobenius K lengths p f) (datumFrobenius K lengths p f)
    (frobenius_compatible K lengths p f) (sourceDatum K lengths) (sourceDatum_fixed K lengths p f)

/-- The derived stabilizer automorphism is the explicit scalar Frobenius. -/
theorem torusStabilizerEquiv_frobenius (f : ℕ) (u : torus K lengths) :
    sourceStabilizerFrobenius K lengths p f (torusStabilizerEquiv K lengths hl hp u) =
      torusStabilizerEquiv K lengths hl hp (frobenius K lengths hp p f u) := by
  apply Subtype.ext
  exact CenteredScalarCoefficientMapR3.coefficients_torus_frobenius K lengths hp p f u

include hl hp in
/-- Lang solvability on the actual stabilizer is proved by scalar roots. -/
theorem source_stabilizer_lang_surjective (f : ℕ) (hf : 0 < f) :
    Function.Surjective (lang (sourceStabilizerFrobenius K lengths p f)) :=
  lang_surjective_of_equivariant_equiv (sourceStabilizerFrobenius K lengths p f)
    (frobenius K lengths hp p f) (torusStabilizerEquiv K lengths hl hp)
    (torusStabilizerEquiv_frobenius K lengths hl hp p f)
    (frobenius_lang_surjective K lengths hp p f hf)

include hl hp in
/-- A given transporter to a fixed datum has an actual Frobenius-fixed
replacement. All stabilizer and Lang facts are constructed internally. -/
theorem exists_fixed_transporter (f : ℕ) (hf : 0 < f)
    (target : Datum K (Index lengths)) (htarget : datumFrobenius K lengths p f target = target)
    (g : (Matrix (Index lengths) (Index lengths) K)ˣ) (hg : g • sourceDatum K lengths = target) :
    ∃ u : fixedSubgroup (matrixFrobenius K lengths p f),
      (u : (Matrix (Index lengths) (Index lengths) K)ˣ) • sourceDatum K lengths = target :=
  LangFixedTransporterR3.exists_fixed_transporter
    (matrixFrobenius K lengths p f) (datumFrobenius K lengths p f)
    (frobenius_compatible K lengths p f) (sourceDatum K lengths) (sourceDatum_fixed K lengths p f)
    target htarget g hg (source_stabilizer_lang_surjective K lengths hl hp p f hf)

include hl hp in
/-- Every fixed datum in the actual source orbit belongs to one orbit of
the actual Frobenius-fixed matrix group. -/
theorem fixed_orbit_eq (f : ℕ) (hf : 0 < f)
    (target : Datum K (Index lengths)) (htarget : datumFrobenius K lengths p f target = target) :
    target ∈ MulAction.orbit (fixedSubgroup (matrixFrobenius K lengths p f)) (sourceDatum K lengths) ↔
      target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths) :=
  LangFixedTransporterR3.mem_orbit_fixed_iff
    (matrixFrobenius K lengths p f) (datumFrobenius K lengths p f)
    (frobenius_compatible K lengths p f) (sourceDatum K lengths) (sourceDatum_fixed K lengths p f)
    target htarget (source_stabilizer_lang_surjective K lengths hl hp p f hf)

include hl hp in
/-- Literal q-power fixed entries of an actual invertible transporter. -/
theorem exists_entrywise_fixed_transporter (f : ℕ) (hf : 0 < f)
    (target : Datum K (Index lengths)) (htarget : datumFrobenius K lengths p f target = target)
    (horbit : target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) K)ˣ
      (sourceDatum K lengths)) :
    ∃ u : (Matrix (Index lengths) (Index lengths) K)ˣ,
      (∀ i j, (u.val i j) ^ (p ^ f) = u.val i j) ∧ u • sourceDatum K lengths = target := by
  obtain ⟨g, hg⟩ := horbit
  obtain ⟨u, hu⟩ := exists_fixed_transporter K lengths hl hp p f hf target htarget g hg
  refine ⟨u.val, ?_, hu⟩
  intro i j
  have h := congrArg (fun v : (Matrix (Index lengths) (Index lengths) K)ˣ => v.val i j) u.property
  exact h

end Feit.CenteredLinearLangDescentR3
