import Feit.InvariantProjectiveCocycle
import Feit.FiniteCocycleCoefficients

/-! The actual finite lower cover constructed from the original invariant
normal representation. No upper projective system or finite factor is supplied. -/

noncomputable section
namespace Feit.InvariantLowerFiniteCoverR13

open CyclicIrreducibleExtension CentralCocycleExtension

variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (L : Subgroup H) [L.Normal]
  (τ : Representation ℂ L V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : L,
    τ.character (conjugationAction L h l) = τ.character l)

abbrev complexFactor := InvariantCharacterIntertwiners.factorCocycle L τ hinv

abbrev Coefficients := FiniteCocycleCoefficients.Coefficients
  (complexFactor L τ hinv) (complexFactor L τ hinv)

instance coefficientsFinite : Finite (Coefficients L τ hinv) :=
  FiniteCocycleCoefficients.coefficients_finite _ _
    (InvariantCharacterIntertwiners.factor_isOfFinOrder L τ hinv)
    (InvariantCharacterIntertwiners.factor_isOfFinOrder L τ hinv)

def cocycle : NormalizedCentralCocycle (H ⧸ L) (Coefficients L τ hinv) :=
  FiniteCocycleCoefficients.first (complexFactor L τ hinv) (complexFactor L τ hinv)

def complexInclusion : Coefficients L τ hinv →* ℂˣ :=
  (Coefficients L τ hinv).subtype

@[simp] theorem cocycle_value (x y : H ⧸ L) :
    complexInclusion L τ hinv (cocycle L τ hinv x y) =
      InvariantCharacterIntertwiners.factor L τ hinv x y := rfl

abbrev Cover := Extension L (cocycle L τ hinv)

instance coverFinite : Finite (Cover L τ hinv) := inferInstance

abbrev originalProjective := InvariantCharacterIntertwiners.projective L τ hinv

@[simp] theorem original_one : originalProjective L τ hinv 1 = 1 :=
  InvariantCharacterIntertwiners.projective_one L τ hinv

theorem original_mul (h k : H) :
    originalProjective L τ hinv h * originalProjective L τ hinv k =
      scalarUnit (complexInclusion L τ hinv
        (cocycle L τ hinv (QuotientGroup.mk' L h) (QuotientGroup.mk' L k))) *
          originalProjective L τ hinv (h * k) :=
  InvariantCharacterIntertwiners.projective_mul L τ hinv h k

@[simp] theorem original_normal (l : L) :
    originalProjective L τ hinv l.val = τ.asGroupHom l :=
  InvariantCharacterIntertwiners.projective_normal L τ hinv l

end Feit.InvariantLowerFiniteCoverR13
