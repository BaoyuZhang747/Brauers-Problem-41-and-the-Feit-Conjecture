import Feit.MatrixCliffordExtension
import Feit.MatchedTensorSystems
import Feit.CliffordPairedBijection

/-! Actual upper and lower Clifford extensions for a cyclotomic matched pullback. -/
noncomputable section

namespace Feit.MatchedCliffordExtensions
open Feit.MatchedPullbackData Feit.MatchedTensorNormal Feit.MatchedTensorSystems
open Feit.MatchedTensorFixedness Feit.ProjectiveCochains Feit.CliffordHom

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c)

local notation "D" => data P e c hc
local notation "U" => lowerSubgroup P c
local notation "R" => upperScalarRepresentation P e c hc
local notation "S" => lowerScalarRepresentation P e c hc
local notation "M" => N'.subgroupOf U

/-- The normal subgroup inside U is the same actual intersection, with its ambient type changed. -/
def lowerIntersectionEquiv : M ≃* (N' ⊓ U : Subgroup V) where
  toFun n := ⟨((n : U) : V), n.property, (n : U).property⟩
  invFun n := ⟨⟨(n : V), n.property.2⟩, n.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem lowerQuotient_kernel : (lowerQuotient (N' := N') P c).ker = M := by
  ext u
  exact QuotientGroup.eq_one_iff (u : V)

/-- The genuine lower-to-upper quotient equivalence induced by inclusion. -/
def quotientEquiv : U ⧸ M ≃* V ⧸ N' :=
  (QuotientGroup.quotientMulEquivOfEq (lowerQuotient_kernel (N' := N') P c).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (lowerQuotient (N' := N') P c)
      (lowerQuotient_surjective P e c hc))

@[simp] theorem quotientEquiv_mk (u : U) :
    quotientEquiv P e c hc (QuotientGroup.mk' M u) = QuotientGroup.mk' N' (u : V) := rfl

abbrev upperNormal : Representation ℂ N' (Fin P.upperDimension → ℂ) :=
  upperNormalForLift P D (data_embed_range P e c hc)

def lowerNormal : Representation ℂ M (Fin P.lowerDimension → ℂ) :=
  (lowerNormalForLift P D (data_embed_range P e c hc)).comp
    (lowerIntersectionEquiv (N' := N') P c).toMonoidHom

instance upperNormal_irreducible : Representation.IsIrreducible (upperNormal P e c hc) :=
  upperNormalForLift_irreducible P D _

instance lowerNormal_irreducible : Representation.IsIrreducible (lowerNormal P e c hc) :=
  (isIrreducible_comp_iff_of_surjective _ _ (lowerIntersectionEquiv (N' := N') P c).surjective).mpr
    (lowerNormalForLift_irreducible P D _)

abbrev upperCharacter : OrdinaryIrreducibleCharacter N' := theta.pullbackOfEquiv e

def lowerCharacter : OrdinaryIrreducibleCharacter M :=
  (lowerCharacterForLift P D (data_embed_range P e c hc)).pullbackOfEquiv
    (lowerIntersectionEquiv (N' := N') P c)

theorem upperNormal_character : (upperNormal P e c hc).character = (upperCharacter (theta := theta) e).character := by
  funext n
  exact congrFun (upperNormalComplex_character P) (e n)

theorem lowerNormal_character : (lowerNormal P e c hc).character = (lowerCharacter P e c hc).character := by
  funext n
  exact congrFun (lowerNormalForLift_character P D (data_embed_range P e c hc))
    (lowerIntersectionEquiv (N' := N') P c n)

theorem lowerCharacter_field : (lowerCharacter P e c hc).field = P.alpha.field := by
  exact ((lowerCharacterForLift P D (data_embed_range P e c hc)).pullback_field
    (lowerIntersectionEquiv (N' := N') P c).toMonoidHom
    (lowerIntersectionEquiv (N' := N') P c).surjective).trans
      (lowerCharacterForLift_field P D _)

local instance upperNonempty : Nonempty (Fin P.upperDimension) := upper_dimension_nonempty P

def upperExtension : Extension N' (upperNormal P e c hc) :=
  MatrixCliffordExtension.ofMappedMatrices coefficientInclusion (upperNormal P e c hc)
    (factor P e c hc) ((R).projective D) ((R).factor_isNormalized D) ((R).hasMatrixFactor D)
    (associated_upper_normal_matrix P D (data_embed_range P e c hc))

def lowerFactor : U ⧸ M → U ⧸ M → cyclotomicClosureˣ :=
  fun q r => factor P e c hc (quotientEquiv P e c hc q) (quotientEquiv P e c hc r)

theorem lowerFactor_normalized : IsNormalized (lowerFactor P e c hc) := by
  constructor
  · intro q
    simpa only [lowerFactor, map_one] using ((R).factor_isNormalized D).1
      (quotientEquiv P e c hc q)
  · intro q
    simpa only [lowerFactor, map_one] using ((R).factor_isNormalized D).2
      (quotientEquiv P e c hc q)

theorem lower_hasFactor : HasMatrixFactor
    (fun u v => lowerFactor P e c hc (QuotientGroup.mk' M u) (QuotientGroup.mk' M v))
    (fun u => ((S).projective D R u : Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure)) :=
  (S).hasMatrixFactor D R

theorem lower_normal_matrix (n : M) :
    (matrixUnitMap coefficientInclusion ((S).projective D R (n : U)) :
      Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) ℂ) =
        LinearMap.toMatrixAlgEquiv' (lowerNormal P e c hc n) :=
  associated_lower_normal_matrix P D (data_embed_range P e c hc)
    (lowerIntersectionEquiv (N' := N') P c n)

def lowerExtension : Extension M (lowerNormal P e c hc) :=
  MatrixCliffordExtension.ofMappedMatrices coefficientInclusion (lowerNormal P e c hc)
    (lowerFactor P e c hc) ((S).projective D R) (lowerFactor_normalized P e c hc)
    (lower_hasFactor P e c hc) (lower_normal_matrix P e c hc)

/-- Factor equality is derived from the actual shared associated matrices and quotient map. -/
theorem factors_compatible (q r : V ⧸ N') :
    (lowerExtension P e c hc).factor ((quotientEquiv P e c hc).symm q)
      ((quotientEquiv P e c hc).symm r) = (upperExtension P e c hc).factor q r := by
  change unitMap coefficientInclusion (factor P e c hc
      (quotientEquiv P e c hc ((quotientEquiv P e c hc).symm q))
      (quotientEquiv P e c hc ((quotientEquiv P e c hc).symm r))) =
    unitMap coefficientInclusion (factor P e c hc q r)
  simp only [MulEquiv.apply_symm_apply]

end Feit.MatchedCliffordExtensions
