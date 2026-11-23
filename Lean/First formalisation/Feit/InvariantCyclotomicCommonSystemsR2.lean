import Feit.FiniteFactorCyclotomicRealizationR2
import Feit.InvariantProjectiveCommonFactors

/-! Two actual invariant irreducible characters construct associated
cyclotomic systems in one common finite roots-of-unity coefficient group.
Their normal representations and factors are the original ones under fixed
complex equivalences. Only the two published finite-cover realizations are
external inputs; projective systems and finite factor groups are constructed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.InvariantCyclotomicCommonSystemsR2

open CentralCocycleExtension ProjectiveMatrixDuality

variable {A B V W : Type} [Group A] [Finite A] [Group B] [Finite B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  (N : Subgroup A) [N.Normal] (M : Subgroup B) [M.Normal]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
  (τ : Representation ℂ M W) [Representation.IsIrreducible τ]
  (hinv : ∀ a : A, ∀ n : N, ρ.character (conjugationAction N a n) = ρ.character n)
  (hinv₀ : ∀ b : B, ∀ m : M, τ.character (conjugationAction M b m) = τ.character m)
  (e : B ⧸ M ≃* A ⧸ N)

abbrev Coefficients := InvariantProjectiveCommonFactors.Coefficients N M ρ τ hinv hinv₀ e

instance coefficientsFinite : Finite (Coefficients N M ρ τ hinv hinv₀ e) :=
  InvariantProjectiveCommonFactors.coefficients_finite N M ρ τ hinv hinv₀ e

abbrev upperFactor := InvariantProjectiveCommonFactors.upperFactor N M ρ τ hinv hinv₀ e
abbrev lowerFactor := InvariantProjectiveCommonFactors.lowerFactor N M ρ τ hinv hinv₀ e
abbrev complexInclusion := InvariantProjectiveCommonFactors.coefficientInclusion N M ρ τ hinv hinv₀ e

/-- The lower factor is pulled back from the same original quotient. -/
def lowerOwnFactor : NormalizedCentralCocycle (B ⧸ M) (Coefficients N M ρ τ hinv hinv₀ e) where
  toFun q r := lowerFactor N M ρ τ hinv hinv₀ e (e q) (e r)
  one_left q := by rw [map_one, NormalizedCentralCocycle.one_left]
  one_right q := by rw [map_one, NormalizedCentralCocycle.one_right]
  cocycle q r s := by
    simpa only [map_mul] using (lowerFactor N M ρ τ hinv hinv₀ e).cocycle (e q) (e r) (e s)

abbrev UpperCover := Extension N (upperFactor N M ρ τ hinv hinv₀ e)
abbrev LowerCover := Extension M (lowerOwnFactor N M ρ τ hinv hinv₀ e)

def coefficientInclusion : Coefficients N M ρ τ hinv hinv₀ e →* cyclotomicClosureˣ :=
  LinearCharacterGalois.closure (complexInclusion N M ρ τ hinv hinv₀ e)

@[simp] theorem coefficientInclusion_coe (z : Coefficients N M ρ τ hinv hinv₀ e) :
    ((coefficientInclusion N M ρ τ hinv hinv₀ e z : cyclotomicClosure) : ℂ) = (z : ℂˣ) :=
  LinearCharacterGalois.closure_coe _ z

local notation "Pc" => InvariantCharacterIntertwiners.projective N ρ hinv
local notation "Qc" => InvariantCharacterIntertwiners.projective M τ hinv₀
local notation "p1" => InvariantCharacterIntertwiners.projective_one N ρ hinv
local notation "q1" => InvariantCharacterIntertwiners.projective_one M τ hinv₀
local notation "pmul" => InvariantProjectiveCommonFactors.upper_mul N M ρ τ hinv hinv₀ e
local notation "qmul" => InvariantProjectiveCommonFactors.lower_mul N M ρ τ hinv hinv₀ e
local notation "pn" => InvariantCharacterIntertwiners.projective_normal N ρ hinv
local notation "qn" => InvariantCharacterIntertwiners.projective_normal M τ hinv₀
local notation "αu" => upperFactor N M ρ τ hinv hinv₀ e
local notation "αl" => lowerOwnFactor N M ρ τ hinv hinv₀ e
local notation "ιc" => complexInclusion N M ρ τ hinv hinv₀ e

variable (hA : BrauerRealisationInput (UpperCover N M ρ τ hinv hinv₀ e))
  (hB : BrauerRealisationInput (LowerCover N M ρ τ hinv hinv₀ e))

abbrev upperNormal := FiniteFactorCyclotomicRealizationR2.normalRepresentation
  N αu ιc Pc p1 pmul ρ pn hA

abbrev lowerNormal := FiniteFactorCyclotomicRealizationR2.normalRepresentation
  M αl ιc Qc q1 qmul τ qn hB

abbrev upper := FiniteFactorCyclotomicRealizationR2.projective N αu ιc Pc p1 pmul ρ pn hA
abbrev lower := FiniteFactorCyclotomicRealizationR2.projective M αl ιc Qc q1 qmul τ qn hB

abbrev upperEquiv := FiniteFactorCyclotomicRealizationR2.normalEquiv N αu ιc Pc p1 pmul ρ pn hA
abbrev lowerEquiv := FiniteFactorCyclotomicRealizationR2.normalEquiv M αl ιc Qc q1 qmul τ qn hB

theorem upper_absolutely_irreducible : Representation.IsIrreducible
    (coordinateScalarExtension cyclotomicClosure.subtype (upperNormal N M ρ τ hinv hinv₀ e hA)) :=
  FiniteFactorCyclotomicRealizationR2.normal_absolutely_irreducible N αu ιc Pc p1 pmul ρ pn hA

theorem lower_absolutely_irreducible : Representation.IsIrreducible
    (coordinateScalarExtension cyclotomicClosure.subtype (lowerNormal N M ρ τ hinv hinv₀ e hB)) :=
  FiniteFactorCyclotomicRealizationR2.normal_absolutely_irreducible M αl ιc Qc q1 qmul τ qn hB

theorem upper_normal_character (n : N) :
    ((upperNormal N M ρ τ hinv hinv₀ e hA).character n : ℂ) = ρ.character n :=
  FiniteFactorCyclotomicRealizationR2.normal_character N αu ιc Pc p1 pmul ρ pn hA n

theorem lower_normal_character (m : M) :
    ((lowerNormal N M ρ τ hinv hinv₀ e hB).character m : ℂ) = τ.character m :=
  FiniteFactorCyclotomicRealizationR2.normal_character M αl ιc Qc q1 qmul τ qn hB m

@[simp] theorem upper_one : upper N M ρ τ hinv hinv₀ e hA 1 = 1 :=
  FiniteFactorCyclotomicRealizationR2.projective_one N αu ιc Pc p1 pmul ρ pn hA

@[simp] theorem lower_one : lower N M ρ τ hinv hinv₀ e hB 1 = 1 :=
  FiniteFactorCyclotomicRealizationR2.projective_one M αl ιc Qc q1 qmul τ qn hB

theorem upper_mul (a b : A) :
    upper N M ρ τ hinv hinv₀ e hA a * upper N M ρ τ hinv hinv₀ e hA b =
      scalar (coefficientInclusion N M ρ τ hinv hinv₀ e
        (upperFactor N M ρ τ hinv hinv₀ e (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) *
          upper N M ρ τ hinv hinv₀ e hA (a * b) :=
  FiniteFactorCyclotomicRealizationR2.projective_mul N αu ιc Pc p1 pmul ρ pn hA a b

theorem lower_mul (a b : B) :
    lower N M ρ τ hinv hinv₀ e hB a * lower N M ρ τ hinv hinv₀ e hB b =
      scalar (coefficientInclusion N M ρ τ hinv hinv₀ e
        (lowerFactor N M ρ τ hinv hinv₀ e
          (e (QuotientGroup.mk' M a)) (e (QuotientGroup.mk' M b)))) *
            lower N M ρ τ hinv hinv₀ e hB (a * b) :=
  FiniteFactorCyclotomicRealizationR2.projective_mul M αl ιc Qc q1 qmul τ qn hB a b

@[simp] theorem upper_normal (n : N) : upper N M ρ τ hinv hinv₀ e hA n.val =
    representationMatrixOver (upperNormal N M ρ τ hinv hinv₀ e hA) n :=
  FiniteFactorCyclotomicRealizationR2.projective_normal N αu ιc Pc p1 pmul ρ pn hA n

@[simp] theorem lower_normal (m : M) : lower N M ρ τ hinv hinv₀ e hB m.val =
    representationMatrixOver (lowerNormal N M ρ τ hinv hinv₀ e hB) m :=
  FiniteFactorCyclotomicRealizationR2.projective_normal M αl ιc Qc q1 qmul τ qn hB m

theorem upper_normal_mul (n : N) (a : A) :
    upper N M ρ τ hinv hinv₀ e hA (n.val * a) =
      representationMatrixOver (upperNormal N M ρ τ hinv hinv₀ e hA) n *
        upper N M ρ τ hinv hinv₀ e hA a :=
  FiniteFactorCyclotomicRealizationR2.projective_normal_mul N αu ιc Pc p1 pmul ρ pn hA n a

theorem lower_normal_mul (m : M) (b : B) :
    lower N M ρ τ hinv hinv₀ e hB (m.val * b) =
      representationMatrixOver (lowerNormal N M ρ τ hinv hinv₀ e hB) m *
        lower N M ρ τ hinv hinv₀ e hB b :=
  FiniteFactorCyclotomicRealizationR2.projective_normal_mul M αl ιc Qc q1 qmul τ qn hB m b

theorem upper_covariance (a : A) (n : N) :
    upper N M ρ τ hinv hinv₀ e hA a *
        representationMatrixOver (upperNormal N M ρ τ hinv hinv₀ e hA) n =
      representationMatrixOver (upperNormal N M ρ τ hinv hinv₀ e hA) (conjugationAction N a n) *
        upper N M ρ τ hinv hinv₀ e hA a :=
  FiniteFactorCyclotomicRealizationR2.projective_covariance N αu ιc Pc p1 pmul ρ pn hA a n

theorem lower_covariance (b : B) (m : M) :
    lower N M ρ τ hinv hinv₀ e hB b *
        representationMatrixOver (lowerNormal N M ρ τ hinv hinv₀ e hB) m =
      representationMatrixOver (lowerNormal N M ρ τ hinv hinv₀ e hB) (conjugationAction M b m) *
        lower N M ρ τ hinv hinv₀ e hB b :=
  FiniteFactorCyclotomicRealizationR2.projective_covariance M αl ιc Qc q1 qmul τ qn hB b m

end Feit.InvariantCyclotomicCommonSystemsR2
