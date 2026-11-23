import Feit.BKNTQuotientFactorR51
import Feit.FiniteCocycleCoefficients

/-! A finite coefficient group for the SAME original inertia-quotient factor.
The retained common-exponent theorem is applied to its complex embedding;
injectivity puts the original factor in the corresponding roots of unity
inside cyclotomicClosure. No normalization or replacement factor is chosen. -/

noncomputable section
namespace Feit.BKNTFiniteCoefficientsR51
open BKNT BKNTOrdinaryInertiaR51 BKNTQuotientFactorR51

variable {G : Type*} [Group G] [Finite G]
  {N : Subgroup G} [N.Normal] {θ : OrdinaryIrreducibleCharacter N}
  (P : AssociatedProjective N θ)

abbrev Quotient := (inertia N θ) ⧸ normal (N := N) (θ := θ)

def complexFactor (q r : Quotient (N := N) (θ := θ)) : ℂˣ :=
  Units.map cyclotomicClosure.subtype.toMonoidHom (originalQuotientFactor P q r)

theorem complexFactor_finiteOrder (q r : Quotient (N := N) (θ := θ)) :
    IsOfFinOrder (complexFactor P q r) := by
  obtain ⟨n, hn, he⟩ := originalQuotientFactor_root P q r
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n, hn, ?_⟩
  change (Units.map cyclotomicClosure.subtype.toMonoidHom
    (originalQuotientFactor P q r)) ^ n = 1
  rw [← map_pow, he, map_one]

def exponent : ℕ := FiniteCocycleCoefficients.exponent (complexFactor P) (complexFactor P)

theorem exponent_pos : 0 < exponent P :=
  FiniteCocycleCoefficients.exponent_pos (complexFactor P) (complexFactor P)
    (complexFactor_finiteOrder P) (complexFactor_finiteOrder P)

abbrev Coefficients := rootsOfUnity (exponent P) cyclotomicClosure

instance coefficients_finite : Finite (Coefficients P) := by
  letI : NeZero (exponent P) := ⟨(exponent_pos P).ne'⟩
  infer_instance

theorem original_factor_mem (q r : Quotient (N := N) (θ := θ)) :
    originalQuotientFactor P q r ∈ rootsOfUnity (exponent P) cyclotomicClosure := by
  apply (mem_rootsOfUnity _ _).mpr
  apply Units.map_injective (f := cyclotomicClosure.subtype.toMonoidHom)
    (by
      intro x y he
      change (x : ℂ) = (y : ℂ) at he
      exact Subtype.ext he)
  have hc := (mem_rootsOfUnity (exponent P) (complexFactor P q r)).mp
    (FiniteCocycleCoefficients.first_mem (complexFactor P) (complexFactor P) q r)
  simpa only [map_pow, map_one, complexFactor] using hc

def finiteFactor : NormalizedCentralCocycle (Quotient (N := N) (θ := θ)) (Coefficients P) where
  toFun q r := ⟨originalQuotientFactor P q r, original_factor_mem P q r⟩
  one_left q := Subtype.ext ((originalQuotientFactor P).one_left q)
  one_right q := Subtype.ext ((originalQuotientFactor P).one_right q)
  cocycle q r s := Subtype.ext ((originalQuotientFactor P).cocycle q r s)

def coefficientInclusion : Coefficients P →* cyclotomicClosureˣ := (Coefficients P).subtype

theorem finiteFactor_apply (g h : inertia N θ) :
    coefficientInclusion P (finiteFactor P (QuotientGroup.mk' normal g)
      (QuotientGroup.mk' normal h)) = P.factor g.val h.val :=
  originalQuotientFactor_apply P g h

end Feit.BKNTFiniteCoefficientsR51

run_cmd do
  for n in [``Feit.BKNTFiniteCoefficientsR51.complexFactor_finiteOrder,
      ``Feit.BKNTFiniteCoefficientsR51.exponent_pos,
      ``Feit.BKNTFiniteCoefficientsR51.original_factor_mem,
      ``Feit.BKNTFiniteCoefficientsR51.finiteFactor_apply] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
