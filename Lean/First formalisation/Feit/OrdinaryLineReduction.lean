import Feit.PrimeLocalLinearCharacters

/-! The exact order of a prescribed complex linear character survives the
constructed finite coefficient field, integral line and prime reduction. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation
open NumberField NumberFieldModularSystem

variable {G : Type*} [Group G] [Finite G]
  {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)

omit [Finite G] in
theorem fieldLine_pow_eq_one_iff (ν : G →* ℂˣ) (n : ℕ) :
    R.fieldLine ν ^ n = 1 ↔ ν ^ n = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact congrArg (fun μ : G →* R.fieldˣ => ((μ g : R.field) : ℂ)) h
  · intro h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun μ : G →* ℂˣ => (μ g : ℂ)) h

omit [Finite G] in
theorem fieldLine_orderOf (ν : G →* ℂˣ) : orderOf (R.fieldLine ν) = orderOf ν :=
  orderOf_eq_orderOf_iff.mpr (R.fieldLine_pow_eq_one_iff ν)

variable (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ℓ n : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]

theorem reducedLine_orderOf (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n)
    (ν : G →* ℂˣ) (hν : ν ^ n = 1) :
    orderOf (IntegralFiniteLine.reducedLine P (R.fieldLine ν)) = orderOf ν := by
  have hfield := (R.fieldLine_pow_eq_one_iff ν n).mpr hν
  exact (IntegralFiniteLine.reducedLine_orderOf P hℓ hn (R.fieldLine ν)
    (fun g => congrArg (fun μ : G →* R.fieldˣ => μ g) hfield)).trans
    (R.fieldLine_orderOf ν)

theorem reducedLine_eq_one_iff (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n)
    (ν : G →* ℂˣ) (hν : ν ^ n = 1) :
    IntegralFiniteLine.reducedLine P (R.fieldLine ν) = 1 ↔ ν = 1 := by
  have he := R.reducedLine_orderOf P hℓ hn ν hν
  constructor
  · intro h
    exact orderOf_eq_one_iff.mp (he.symm.trans (orderOf_eq_one_iff.mpr h))
  · intro h
    exact orderOf_eq_one_iff.mp (he.trans (orderOf_eq_one_iff.mpr h))

end Feit.FiniteCyclotomicRealisation
