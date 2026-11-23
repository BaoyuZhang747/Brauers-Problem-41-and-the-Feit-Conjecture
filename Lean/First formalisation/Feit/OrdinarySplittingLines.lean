import Feit.OrdinaryLineReduction
import Feit.OrdinarySplittingInertiaWeights

/-! Actual ordinary linear characters map multiplicatively to the splitting
residue field. A prime-to-residue exponent preserves their exact order even
after restriction along a complementary group homomorphism. -/

noncomputable section
namespace Feit.IntegralFiniteLine

open NumberField
variable {F G : Type*} [Field F] [Group G] [Finite G]

def integersHom : (G →* Fˣ) →* (G →* (𝓞 F)ˣ) where
  toFun := integers
  map_one' := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Subtype.ext
    rfl
  map_mul' ν μ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Subtype.ext
    rfl

end Feit.IntegralFiniteLine

namespace Feit.FiniteCyclotomicRealisation

open NumberField NumberFieldModularSystem
variable {G : Type} [Group G] [Finite G]
  {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)

def fieldLineHom : (G →* ℂˣ) →* (G →* R.fieldˣ) where
  toFun := R.fieldLine
  map_one' := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Subtype.ext
    rfl
  map_mul' ν μ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Subtype.ext
    rfl

variable (P : Ideal (𝓞 R.field)) [P.IsPrime]
  (E : Type) [Field E] [Algebra (residueField R.field P) E]

/-- The literal multiplicative map from complex finite-group lines through
their fixed finite realization field, prime-local ring and residue extension. -/
def splittingLineHom : (G →* ℂˣ) →* (G →* Eˣ) :=
  (MonoidHom.compHom (Units.map (algebraMap (residueField R.field P) E).toMonoidHom)).comp
    ((MonoidHom.compHom (Units.map
      (algebraMap (localRing R.field P) (residueField R.field P)).toMonoidHom)).comp
      ((MonoidHom.compHom (Units.map
        (algebraMap (𝓞 R.field) (localRing R.field P)).toMonoidHom)).comp
        (IntegralFiniteLine.integersHom.comp R.fieldLineHom)))

theorem splittingLineHom_apply (ν : G →* ℂˣ) :
    R.splittingLineHom P E ν = StableIntegralLattice.extendedResidueLine
      (k := residueField R.field P) (E := E)
      (IntegralFiniteLine.localLine P (R.fieldLine ν)) := rfl

theorem splittingLineHom_value_one (ν : G →* ℂˣ) (g : G) (hν : ν g = 1) :
    R.splittingLineHom P E ν g = 1 := by
  have hi : IntegralFiniteLine.integers (R.fieldLine ν) g = 1 := by
    apply Units.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hν
  change (Units.map (algebraMap (residueField R.field P) E).toMonoidHom)
    ((Units.map (algebraMap (localRing R.field P) (residueField R.field P)).toMonoidHom)
      ((Units.map (algebraMap (𝓞 R.field) (localRing R.field P)).toMonoidHom)
        (IntegralFiniteLine.integers (R.fieldLine ν) g))) = 1
  rw [hi]
  simp only [map_one]

variable {H : Type} [Group H] [Finite H]

omit [Finite G] [Finite H] in
theorem fieldLine_comp_orderOf (ν : G →* ℂˣ) (ι : H →* G) :
    orderOf ((R.fieldLine ν).comp ι) = orderOf (ν.comp ι) := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact congrArg (fun μ : H →* R.fieldˣ => ((μ g : R.field) : ℂ)) h
  · intro h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun μ : H →* ℂˣ => (μ g : ℂ)) h

theorem splittingLine_comp_orderOf {ℓ n : ℕ}
    [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
    (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n)
    (ν : G →* ℂˣ) (hν : ν ^ n = 1) (ι : H →* G) :
    orderOf ((R.splittingLineHom P E ν).comp ι) = orderOf (ν.comp ι) := by
  have hfield : ∀ g : H, (R.fieldLine ν).comp ι g ^ n = 1 := by
    intro g
    exact congrArg (fun μ : G →* R.fieldˣ => μ (ι g))
      ((R.fieldLine_pow_eq_one_iff ν n).mpr hν)
  have hr := IntegralFiniteLine.reducedLine_orderOf P hℓ hn
    ((R.fieldLine ν).comp ι) hfield
  have hvalue (g : H) : (((R.splittingLineHom P E ν).comp ι) g : E) =
      algebraMap (residueField R.field P) E
        (IntegralFiniteLine.reducedLine P ((R.fieldLine ν).comp ι) g : residueField R.field P) := rfl
  have he : orderOf ((R.splittingLineHom P E ν).comp ι) =
      orderOf (IntegralFiniteLine.reducedLine P ((R.fieldLine ν).comp ι)) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro j
    constructor
    · intro h
      apply MonoidHom.ext
      intro g
      apply Units.ext
      apply (algebraMap (residueField R.field P) E).injective
      have hv := congrArg (fun μ : H →* Eˣ => (μ g : E)) h
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, hvalue,
        Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one] using hv
    · intro h
      apply MonoidHom.ext
      intro g
      apply Units.ext
      have hv := congrArg (fun μ : H →* (residueField R.field P)ˣ =>
        algebraMap (residueField R.field P) E (μ g : residueField R.field P)) h
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, hvalue,
        Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one] using hv
  exact he.trans (hr.trans (R.fieldLine_comp_orderOf ν ι))

end Feit.FiniteCyclotomicRealisation
