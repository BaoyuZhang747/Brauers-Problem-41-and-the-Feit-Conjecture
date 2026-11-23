import Feit.CenteredUnitaryCayleyJordanR3
import Feit.CenteredUnitaryTraceCharacterR3

/-! Exact finite coordinates for the twisted Springer formula in Kawanaka
(1985), Sections 1.2--1.3. The parameter is eta = sigma(delta), so eta^q =
delta. The resulting rational formula is the already constructed Cayley map.
On the genuine signed-form U2 its local trace pairing is the actual descended
trace defining theta. The local identity (-transpose)(-D^transpose) = D does
not assert that negative transpose is a globally rational opposition for the
signed form; that separate comparison is deliberately not used here. -/

noncomputable section
namespace Feit.UnitaryKawanakaFiniteCoordinatesR3
open QuadraticFiniteFieldTraceOneR2 CenteredUnitaryCayleyR2
open CenteredUnitaryFiltrationR2 CenteredUnitaryTraceHomR2
open CenteredUnitaryCayleyJordanR3 CenteredJordanSumR2
open WeightedTraceFunctionalR2 AllCharacteristicCayleyR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- Kawanaka's trace-one parameter, with the convention change explicit. -/
def referenceParameter : K := sigma F K hquad (delta F K hquad)

theorem referenceParameter_pow_card :
    referenceParameter F K hquad ^ Nat.card F = delta F K hquad := by
  rw [← sigma_apply F K hquad]
  exact sigma_involutive F K hquad (delta F K hquad)

theorem referenceParameter_trace_one :
    referenceParameter F K hquad + referenceParameter F K hquad ^ Nat.card F = 1 := by
  rw [referenceParameter_pow_card]
  exact sigma_delta_add_delta F K hquad

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The literal twisted formula (u-1)(eta^q u + eta I)^(-1). -/
def referenceMap (u : SourceMatrix K lengths) : SourceMatrix K lengths :=
  (u - 1) * Ring.inverse
    (referenceParameter F K hquad ^ Nat.card F • u +
      referenceParameter F K hquad • (1 : SourceMatrix K lengths))

theorem referenceMap_eq_sourceCayley (u : SourceMatrix K lengths) :
    referenceMap F K hquad lengths u = sourceCayley F K hquad lengths u := by
  rw [referenceMap, referenceParameter_pow_card, sourceCayley_formula]
  rfl

/-- The denominator is an actual unit on every unipotent matrix. -/
theorem reference_denominator_isUnit (u : SourceMatrix K lengths)
    (hu : IsNilpotent (u - 1)) :
    IsUnit (referenceParameter F K hquad ^ Nat.card F • u +
      referenceParameter F K hquad • (1 : SourceMatrix K lengths)) := by
  rw [referenceParameter_pow_card]
  exact cayley_denominator_isUnit _ _ (delta_add_sigma F K hquad) u hu

/-- In particular, the reference map recovers the explicit positive-grade
nilpotent from the already constructed rational unipotent element. -/
theorem referenceMap_unipotent :
    referenceMap F K hquad lengths (unipotent lengths F K hquad).val.val =
      positiveElement (K := K) lengths := by
  rw [referenceMap_eq_sourceCayley, unipotent_val]
  exact cayley_uncayley _ _ (delta_add_sigma F K hquad) _
    (positiveElement_nilpotent lengths)

omit [Fintype S] in
/-- Only this local opposition identity is needed for the pairing below. -/
theorem negative_transpose_positive :
    -(positiveElement (K := K) lengths).transpose = shiftOperator lengths K := by
  simp only [positiveElement, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

/-- Literal trace pairing with the local opposite of e = -D^transpose. -/
def localPairing (X : SourceMatrix K lengths) : K :=
  Matrix.trace (-(positiveElement (K := K) lengths).transpose * X)

theorem localPairing_eq_trace (X : SourceMatrix K lengths) :
    localPairing (K := K) lengths X = Matrix.trace (shiftOperator lengths K * X) := by
  rw [localPairing, negative_transpose_positive]

/-- Higher filtration terms are killed by the actual degree-minus-two trace
functional. No quadratic field trace is inserted into this pairing. -/
theorem reference_pairing_eq_trace (u : second F K hquad lengths) :
    localPairing (K := K) lengths (referenceMap F K hquad lengths u.val.val) =
      Matrix.trace (shiftOperator lengths K * (u.val.val - 1)) := by
  rw [localPairing_eq_trace, referenceMap_eq_sourceCayley]
  exact traceAgainst_eq_of_sub_mem (weights lengths) (-2) 4 (by decide)
    (shiftOperator lengths K) _ _ (shiftOperator_mem_grade lengths K)
    (sourceCayley_error_mem_filtration F K hquad lengths 2 (by decide) u)

theorem reference_pairing_mem_range (u : second F K hquad lengths) :
    localPairing (K := K) lengths (referenceMap F K hquad lengths u.val.val) ∈
      Set.range (algebraMap F K) := by
  rw [reference_pairing_eq_trace]
  exact trace_mem_range F K hquad lengths u

/-- Unique descent of the literal reference pairing, rather than a new trace
normalization. Its image in K is exactly the displayed matrix pairing. -/
def referencePairingValue (u : second F K hquad lengths) : F :=
  (reference_pairing_mem_range F K hquad lengths u).choose

theorem algebraMap_referencePairingValue (u : second F K hquad lengths) :
    algebraMap F K (referencePairingValue F K hquad lengths u) =
      localPairing (K := K) lengths (referenceMap F K hquad lengths u.val.val) :=
  (reference_pairing_mem_range F K hquad lengths u).choose_spec

theorem referencePairingValue_eq_traceHom (u : second F K hquad lengths) :
    referencePairingValue F K hquad lengths u = (traceHom F K hquad lengths u).toAdd := by
  apply (algebraMap F K).injective
  rw [algebraMap_referencePairingValue, reference_pairing_eq_trace, algebraMap_traceHom]

/-- The reference pairing on actual U2 is a group homomorphism, as proved
from its equality with the literal finite trace homomorphism. -/
def referenceTraceHom : second F K hquad lengths →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (referencePairingValue F K hquad lengths u)
  map_one' := by
    change Multiplicative.ofAdd (referencePairingValue F K hquad lengths 1) = 1
    rw [referencePairingValue_eq_traceHom]
    exact (traceHom F K hquad lengths).map_one
  map_mul' u v := by
    change Multiplicative.ofAdd (referencePairingValue F K hquad lengths (u * v)) =
      Multiplicative.ofAdd (referencePairingValue F K hquad lengths u) *
        Multiplicative.ofAdd (referencePairingValue F K hquad lengths v)
    simp only [referencePairingValue_eq_traceHom]
    exact (traceHom F K hquad lengths).map_mul u v

theorem referenceTraceHom_eq : referenceTraceHom F K hquad lengths = traceHom F K hquad lengths := by
  ext u
  exact referencePairingValue_eq_traceHom F K hquad lengths u

/-- An independently constructed opposition can use exactly this interface:
only its proved value on the actual e is needed for the scalar calculation. -/
theorem trace_opposition_referenceMap
    (op : SourceMatrix K lengths → SourceMatrix K lengths)
    (he : op (positiveElement lengths) = shiftOperator lengths K)
    (u : second F K hquad lengths) :
    Matrix.trace (op (positiveElement lengths) * referenceMap F K hquad lengths u.val.val) =
      algebraMap F K (traceHom F K hquad lengths u).toAdd := by
  rw [he, algebraMap_traceHom]
  exact (localPairing_eq_trace K lengths _).symm.trans
    (reference_pairing_eq_trace F K hquad lengths u)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The actual nontrivial prime-trace additive character composed with the
descended reference pairing, on the same genuine U2. -/
def referenceTheta : second F K hquad lengths →* ℂˣ :=
  (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F).comp
    (referenceTraceHom F K hquad lengths)

theorem referenceTheta_eq :
    referenceTheta F K hquad lengths p = CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths := by
  rw [referenceTheta, referenceTraceHom_eq]
  rfl

theorem theta_reference_formula (u : second F K hquad lengths) :
    (CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p
        (Algebra.trace (ZMod p) F (referencePairingValue F K hquad lengths u)) := by
  rw [referencePairingValue_eq_traceHom, CenteredUnitaryTraceCharacterR3.theta_apply]

end Feit.UnitaryKawanakaFiniteCoordinatesR3
