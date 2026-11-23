import Feit.CenteredSignedDatumFrobeniusR3
import Feit.CenteredLinearLangDescentR3

/-! Concrete transporter descent for the actual signed-form twisted
Frobenius on centered integer-graded data. Scalar inverse-Frobenius Lang
solutions are proved roots, and the exact source stabilizer is identified.
The result retains the transported signed form and literal Gram equation.
Identification with a finite unitary group requires the separate matching
of the chosen Frobenius power with the size of the quadratic base field. -/

noncomputable section
namespace Feit.CenteredTwistedLangDescentR3
open CenteredJordanSumR2 GradedMatrixDatumActionR3 CenteredUnitaryDatumCorrectionR3
open CenteredSignedDatumFrobeniusR3 CenteredInvertibleCentralizerR3
open CenteredScalarTorusLangR3 LangFixedTransporterR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) [Field L] [IsAlgClosed L]
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (ι : K →+* L) (p : ℕ) [Fact p.Prime] [CharP L p]

/-- The actual ambient form-twisted matrix automorphism. -/
def matrixFrobenius (m : ℕ) :
    (Matrix (Index lengths) (Index lengths) L)ˣ ≃*
      (Matrix (Index lengths) (Index lengths) L)ˣ :=
  MatrixGraphFrobeniusR3.twisted (iterateFrobeniusEquiv L p m)
    (extendedHermitianUnit F K hquad lengths ι)

/-- The compatible automorphism of all literal integer projectors and the operator. -/
def datumFrobenius (m : ℕ) : Datum L (Index lengths) ≃ Datum L (Index lengths) :=
  GradedMatrixDatumGraphR3.twisted (iterateFrobeniusEquiv L p m)
    (extendedHermitianUnit F K hquad lengths ι)

theorem frobenius_compatible (m : ℕ)
    (u : (Matrix (Index lengths) (Index lengths) L)ˣ) (d : Datum L (Index lengths)) :
    datumFrobenius F K L hquad lengths ι p m (u • d) =
      matrixFrobenius F K L hquad lengths ι p m u • datumFrobenius F K L hquad lengths ι p m d :=
  GradedMatrixDatumGraphR3.twisted_smul (iterateFrobeniusEquiv L p m)
    (extendedHermitianUnit F K hquad lengths ι) u d

theorem sourceDatum_fixed (m : ℕ) :
    datumFrobenius F K L hquad lengths ι p m (sourceDatum L lengths) = sourceDatum L lengths :=
  twisted_sourceDatum F K hquad lengths ι (iterateFrobeniusEquiv L p m)

def sourceStabilizerFrobenius (m : ℕ) :
    MulAction.stabilizer (Matrix (Index lengths) (Index lengths) L)ˣ (sourceDatum L lengths) ≃*
      MulAction.stabilizer (Matrix (Index lengths) (Index lengths) L)ˣ (sourceDatum L lengths) :=
  stabilizerAut (matrixFrobenius F K L hquad lengths ι p m)
    (datumFrobenius F K L hquad lengths ι p m)
    (frobenius_compatible F K L hquad lengths ι p m)
    (sourceDatum L lengths) (sourceDatum_fixed F K L hquad lengths ι p m)

variable (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)

/-- The actual ambient twist on the scalar matrix torus is inverse-Frobenius. -/
theorem matrixFrobenius_torus (m : ℕ) (u : torus L lengths) :
    matrixFrobenius F K L hquad lengths ι p m u.val =
      (inverseFrobenius L lengths hp p m u).val := by
  obtain ⟨c, rfl⟩ := (coordinates L lengths hp).surjective u
  rw [inverseFrobenius_coordinates]
  change MatrixGraphFrobeniusR3.twisted (iterateFrobeniusEquiv L p m)
    (extendedHermitianUnit F K hquad lengths ι) (scalarUnitHom lengths c) = _
  rw [extendedHermitianUnit_eq_formUnit, CenteredScalarTorusFrobeniusR3.twisted_scalar]
  rfl

theorem torusStabilizerEquiv_frobenius (m : ℕ) (u : torus L lengths) :
    sourceStabilizerFrobenius F K L hquad lengths ι p m
        (CenteredLinearLangDescentR3.torusStabilizerEquiv L lengths hl hp u) =
      CenteredLinearLangDescentR3.torusStabilizerEquiv L lengths hl hp
        (inverseFrobenius L lengths hp p m u) := by
  apply Subtype.ext
  exact matrixFrobenius_torus F K L hquad lengths ι p hp m u

include hl hp in
/-- Actual source-stabilizer Lang surjectivity, proved by inverse-power roots. -/
theorem source_stabilizer_lang_surjective (m : ℕ) :
    Function.Surjective (lang (sourceStabilizerFrobenius F K L hquad lengths ι p m)) :=
  lang_surjective_of_equivariant_equiv (sourceStabilizerFrobenius F K L hquad lengths ι p m)
    (inverseFrobenius L lengths hp p m)
    (CenteredLinearLangDescentR3.torusStabilizerEquiv L lengths hl hp)
    (torusStabilizerEquiv_frobenius F K L hquad lengths ι p hl hp m)
    (inverseFrobenius_lang_surjective L lengths hp p m)

include hl hp in
/-- Every actual transporter to a fixed target admits a fixed replacement,
with no stabilizer-identification or Lang premise. -/
theorem exists_fixed_transporter (m : ℕ) (target : Datum L (Index lengths))
    (htarget : datumFrobenius F K L hquad lengths ι p m target = target)
    (g : (Matrix (Index lengths) (Index lengths) L)ˣ) (hg : g • sourceDatum L lengths = target) :
    ∃ u : fixedSubgroup (matrixFrobenius F K L hquad lengths ι p m),
      (u : (Matrix (Index lengths) (Index lengths) L)ˣ) • sourceDatum L lengths = target :=
  LangFixedTransporterR3.exists_fixed_transporter
    (matrixFrobenius F K L hquad lengths ι p m) (datumFrobenius F K L hquad lengths ι p m)
    (frobenius_compatible F K L hquad lengths ι p m)
    (sourceDatum L lengths) (sourceDatum_fixed F K L hquad lengths ι p m)
    target htarget g hg (source_stabilizer_lang_surjective F K L hquad lengths ι p hl hp m)

include hl hp in
theorem fixed_orbit_eq (m : ℕ) (target : Datum L (Index lengths))
    (htarget : datumFrobenius F K L hquad lengths ι p m target = target) :
    target ∈ MulAction.orbit (fixedSubgroup (matrixFrobenius F K L hquad lengths ι p m))
        (sourceDatum L lengths) ↔
      target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) L)ˣ (sourceDatum L lengths) :=
  LangFixedTransporterR3.mem_orbit_fixed_iff
    (matrixFrobenius F K L hquad lengths ι p m) (datumFrobenius F K L hquad lengths ι p m)
    (frobenius_compatible F K L hquad lengths ι p m)
    (sourceDatum L lengths) (sourceDatum_fixed F K L hquad lengths ι p m)
    target htarget (source_stabilizer_lang_surjective F K L hquad lengths ι p hl hp m)

include hl hp in
/-- The constructed fixed transporter preserves the literal transported
signed form under q-power transpose. No further matrix is substituted. -/
theorem exists_gram_transporter (m : ℕ) (target : Datum L (Index lengths))
    (htarget : datumFrobenius F K L hquad lengths ι p m target = target)
    (horbit : target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) L)ˣ
      (sourceDatum L lengths)) :
    ∃ u : (Matrix (Index lengths) (Index lengths) L)ˣ,
      (u.val.map (fun x : L => x ^ (p ^ m))).transpose *
          (extendedHermitianUnit F K hquad lengths ι).val * u.val =
        (extendedHermitianUnit F K hquad lengths ι).val ∧
      u • sourceDatum L lengths = target := by
  obtain ⟨g, hg⟩ := horbit
  obtain ⟨u, hu⟩ := exists_fixed_transporter F K L hquad lengths ι p hl hp m target htarget g hg
  refine ⟨u.val, ?_, hu⟩
  exact (MatrixGraphFrobeniusR3.twisted_fixed_iff_gram (iterateFrobeniusEquiv L p m)
    (extendedHermitianUnit F K hquad lengths ι) u.val).mp u.property

end Feit.CenteredTwistedLangDescentR3
