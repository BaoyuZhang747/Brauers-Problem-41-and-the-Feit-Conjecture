import Feit.CenteredTwistedLangDescentR3
import Feit.CenteredUnitaryFixedPointsR3

/-! Rational orbit descent to the actual finite signed unitary group.
The characteristic and positive Frobenius exponent are derived from the
finite base field. The transporter descends through the literal coefficient
embedding, and the algebraic-closure endpoint constructs that embedding.
No Lang, stabilizer-identification or prime-power matching premise is used. -/

noncomputable section
namespace Feit.CenteredUnitaryRationalOrbitR3
open CenteredJordanSumR2 GradedMatrixDatumActionR3 CenteredUnitaryDatumCorrectionR3
open CenteredSignedDatumFrobeniusR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryFixedPointsR3 FiniteFieldFixedMatricesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual q-power signed-form Frobenius on integer-projector data. -/
def datumFrobenius : Datum L (Index lengths) ≃ Datum L (Index lengths) :=
  GradedMatrixDatumGraphR3.twisted (qFrobeniusEquiv F L)
    (extendedHermitianUnit F K hquad lengths e.toRingHom)

omit [IsAlgClosed L] in
@[simp] theorem sourceDatum_fixed :
    datumFrobenius F K L hquad e lengths (sourceDatum L lengths) = sourceDatum L lengths :=
  twisted_sourceDatum F K hquad lengths e.toRingHom (qFrobeniusEquiv F L)

variable (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)

include hl hp in
/-- A fixed target in the geometric matrix orbit is reached by an actual
finite signed unitary matrix, under the literal coefficient embedding. -/
theorem exists_unitary_transporter (target : Datum L (Index lengths))
    (htarget : datumFrobenius F K L hquad e lengths target = target)
    (horbit : target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) L)ˣ
      (sourceDatum L lengths)) :
    ∃ u : unitarySubgroup F K hquad lengths,
      unitEmbedding e.toRingHom u.val • sourceDatum L lengths = target := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hpchar⟩ := CharP.exists F
  let : CharP F p := hpchar
  obtain ⟨m, hprime, hcard⟩ := FiniteField.card F p
  let : Fact p.Prime := ⟨hprime⟩
  let : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have hσ : qFrobeniusEquiv F L = iterateFrobeniusEquiv L p (m : ℕ) := by
    ext x
    rw [qFrobeniusEquiv_apply, Nat.card_eq_fintype_card, hcard]
    rfl
  have htarget' : CenteredTwistedLangDescentR3.datumFrobenius
      F K L hquad lengths e.toRingHom p (m : ℕ) target = target := by
    simpa only [datumFrobenius, CenteredTwistedLangDescentR3.datumFrobenius, hσ] using htarget
  obtain ⟨g, hg⟩ := horbit
  obtain ⟨u, hu⟩ := CenteredTwistedLangDescentR3.exists_fixed_transporter
    F K L hquad lengths e.toRingHom p hl hp (m : ℕ) target htarget' g hg
  have humem : u.val ∈ ambientFixed F K L hquad e lengths := by
    change ambientFrobenius F K L hquad e lengths u.val = u.val
    simpa only [LangFixedTransporterR3.mem_fixedSubgroup, ambientFrobenius,
      CenteredTwistedLangDescentR3.matrixFrobenius, hσ] using u.property
  obtain ⟨v, hv⟩ := (unitaryFixedEquiv F K L hquad e lengths).surjective ⟨u.val, humem⟩
  refine ⟨v, ?_⟩
  have hv' : unitEmbedding e.toRingHom v.val = u.val := congrArg Subtype.val hv
  rw [hv']
  exact hu

include hl hp in
theorem unitary_transporter_iff_orbit (target : Datum L (Index lengths))
    (htarget : datumFrobenius F K L hquad e lengths target = target) :
    (∃ u : unitarySubgroup F K hquad lengths,
      unitEmbedding e.toRingHom u.val • sourceDatum L lengths = target) ↔
      target ∈ MulAction.orbit (Matrix (Index lengths) (Index lengths) L)ˣ
        (sourceDatum L lengths) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨unitEmbedding e.toRingHom u.val, hu⟩
  · exact exists_unitary_transporter F K L hquad e lengths hl hp target htarget

include hl hp in
omit [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] in
/-- The algebraic-closure version constructs the quadratic-field embedding;
the resulting transporter is still an element of the original finite group. -/
theorem exists_algebraicClosure_unitary_transporter
    (target : Datum (AlgebraicClosure F) (Index lengths))
    (htarget : datumFrobenius F K (AlgebraicClosure F) hquad
      (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths target = target)
    (horbit : target ∈ MulAction.orbit
      (Matrix (Index lengths) (Index lengths) (AlgebraicClosure F))ˣ
      (sourceDatum (AlgebraicClosure F) lengths)) :
    ∃ u : unitarySubgroup F K hquad lengths,
      unitEmbedding (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad).toRingHom u.val •
        sourceDatum (AlgebraicClosure F) lengths = target :=
  exists_unitary_transporter F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) lengths hl hp target htarget horbit

end Feit.CenteredUnitaryRationalOrbitR3
