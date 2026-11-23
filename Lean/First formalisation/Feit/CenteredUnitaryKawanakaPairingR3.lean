import Feit.CenteredUnitaryOppositionR3
import Feit.UnitaryKawanakaFiniteCoordinatesR3

/-! The actual Frobenius-compatible opposition in the finite reference
pairing. The opposition is constructed from norm solutions, not supplied as
an argument. Unique scalar descent gives exactly the original U2 trace and
theta, with no quadratic field trace or new normalization. -/

noncomputable section
namespace Feit.CenteredUnitaryKawanakaPairingR3
open CenteredUnitaryOppositionR3 UnitaryKawanakaFiniteCoordinatesR3
open CenteredUnitaryCayleyJordanR3 CenteredUnitaryCayleyR2
open CenteredUnitaryTraceHomR2 CenteredUnitaryFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- Literal reference bilinear pairing with the constructed rational opposition. -/
def pairing (u : second F K hquad lengths) : K :=
  Matrix.trace (finiteOpposition F K hquad lengths (positiveElement lengths) *
    referenceMap F K hquad lengths u.val.val)

theorem pairing_eq_traceHom (u : second F K hquad lengths) :
    pairing F K hquad lengths u = algebraMap F K (traceHom F K hquad lengths u).toAdd :=
  trace_opposition_referenceMap F K hquad lengths
    (finiteOpposition F K hquad lengths) (finiteOpposition_positive F K hquad lengths) u

theorem pairing_mem_range (u : second F K hquad lengths) :
    pairing F K hquad lengths u ∈ Set.range (algebraMap F K) :=
  ⟨(traceHom F K hquad lengths u).toAdd, (pairing_eq_traceHom F K hquad lengths u).symm⟩

/-- The unique F-value of the displayed K-valued matrix pairing. -/
def pairingValue (u : second F K hquad lengths) : F :=
  (pairing_mem_range F K hquad lengths u).choose

theorem algebraMap_pairingValue (u : second F K hquad lengths) :
    algebraMap F K (pairingValue F K hquad lengths u) = pairing F K hquad lengths u :=
  (pairing_mem_range F K hquad lengths u).choose_spec

theorem pairingValue_eq_traceHom (u : second F K hquad lengths) :
    pairingValue F K hquad lengths u = (traceHom F K hquad lengths u).toAdd := by
  apply (algebraMap F K).injective
  rw [algebraMap_pairingValue, pairing_eq_traceHom]

def pairingTraceHom : second F K hquad lengths →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (pairingValue F K hquad lengths u)
  map_one' := by
    change Multiplicative.ofAdd (pairingValue F K hquad lengths 1) = 1
    rw [pairingValue_eq_traceHom]
    exact (traceHom F K hquad lengths).map_one
  map_mul' u v := by
    change Multiplicative.ofAdd (pairingValue F K hquad lengths (u * v)) =
      Multiplicative.ofAdd (pairingValue F K hquad lengths u) *
        Multiplicative.ofAdd (pairingValue F K hquad lengths v)
    simp only [pairingValue_eq_traceHom]
    exact (traceHom F K hquad lengths).map_mul u v

theorem pairingTraceHom_eq : pairingTraceHom F K hquad lengths = traceHom F K hquad lengths := by
  ext u
  exact pairingValue_eq_traceHom F K hquad lengths u

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def theta : second F K hquad lengths →* ℂˣ :=
  (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F).comp
    (pairingTraceHom F K hquad lengths)

theorem theta_eq : theta F K hquad lengths p =
    CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths := by
  rw [theta, pairingTraceHom_eq]
  rfl

theorem theta_formula (u : second F K hquad lengths) :
    (theta F K hquad lengths p u : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p
        (Algebra.trace (ZMod p) F (pairingValue F K hquad lengths u)) := by
  rw [theta_eq, pairingValue_eq_traceHom, CenteredUnitaryTraceCharacterR3.theta_apply]

end Feit.CenteredUnitaryKawanakaPairingR3
