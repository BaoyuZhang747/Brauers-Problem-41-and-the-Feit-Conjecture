import Feit.MatchedCliffordBijection
import Feit.AssociatedIntermediate
import Feit.MatchedPullbackIndices

/-! Actual matched Clifford bijections at every intermediate group, with one fixed matrix pair. -/
noncomputable section
namespace Feit.MatchedIntermediateClifford
open Feit.MatchedPullbackData Feit.MatchedTensorNormal Feit.ProjectiveCochains
open Feit.MatchedTensorFixedness Feit.CliffordHom

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c) (J : Subgroup V) (hNJ : N' ≤ J)

local notation "D" => data P e c hc
local notation "U" => lowerSubgroup P c
local notation "R" => upperScalarRepresentation P e c hc
local notation "S" => lowerScalarRepresentation P e c hc
local notation "UJ" => (J ⊓ U : Subgroup V)
local notation "NJ" => N'.subgroupOf J
local notation "MJ" => N'.subgroupOf UJ

/-- The same lower normal group, identified inside the intermediate lower group. -/
def lowerIntersectionEquiv : MJ ≃* (N' ⊓ U : Subgroup V) where
  toFun n := ⟨((n : UJ) : V), n.property, (n : UJ).property.2⟩
  invFun n := ⟨⟨(n : V), hNJ n.property.1, n.property.2⟩, n.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Literal restriction of the original upper normal representation. -/
def upperNormal (hNJ : N' ≤ J) : Representation ℂ NJ (Fin P.upperDimension → ℂ) :=
  (MatchedCliffordExtensions.upperNormal P e c hc).comp (normalInclusionAt N' J)

def lowerNormal : Representation ℂ MJ (Fin P.lowerDimension → ℂ) :=
  (lowerNormalForLift P D (data_embed_range P e c hc)).comp
    (lowerIntersectionEquiv P c J hNJ).toMonoidHom

instance upperNormal_irreducible : Representation.IsIrreducible (upperNormal P e c hc J hNJ) :=
  restricted_normal_irreducible N' J (MatchedCliffordExtensions.upperNormal P e c hc) hNJ

instance lowerNormal_irreducible : Representation.IsIrreducible (lowerNormal P e c hc J hNJ) :=
  (isIrreducible_comp_iff_of_surjective _ _ (lowerIntersectionEquiv P c J hNJ).surjective).mpr
    (lowerNormalForLift_irreducible P D _)

def upperCharacter : OrdinaryIrreducibleCharacter NJ :=
  (theta.pullbackOfEquiv e).pullback (normalInclusionAt N' J)
    (normalInclusionAt_surjective N' J hNJ)

def lowerCharacter : OrdinaryIrreducibleCharacter MJ :=
  (lowerCharacterForLift P D (data_embed_range P e c hc)).pullbackOfEquiv
    (lowerIntersectionEquiv P c J hNJ)

theorem upperNormal_character :
    (upperNormal P e c hc J hNJ).character = (upperCharacter (theta := theta) e J hNJ).character := by
  funext n
  exact congrFun (MatchedCliffordExtensions.upperNormal_character P e c hc) (normalInclusionAt N' J n)

theorem lowerNormal_character :
    (lowerNormal P e c hc J hNJ).character = (lowerCharacter P e c hc J hNJ).character := by
  funext n
  exact congrFun (lowerNormalForLift_character P D (data_embed_range P e c hc))
    (lowerIntersectionEquiv P c J hNJ n)

theorem lowerCharacter_field : (lowerCharacter P e c hc J hNJ).field = P.alpha.field :=
  ((lowerCharacterForLift P D (data_embed_range P e c hc)).pullback_field
    (lowerIntersectionEquiv P c J hNJ).toMonoidHom
    (lowerIntersectionEquiv P c J hNJ).surjective).trans (lowerCharacterForLift_field P D _)

local instance upperNonempty : Nonempty (Fin P.upperDimension) := upper_dimension_nonempty P

/-- No representative is reselected: this is the literal restriction of the original extension. -/
def upperExtension : Extension NJ (upperNormal P e c hc J hNJ) :=
  (MatchedCliffordExtensions.upperExtension P e c hc).restrictTo J

def lowerFactor : UJ ⧸ MJ → UJ ⧸ MJ → cyclotomicClosureˣ :=
  fun q r => AssociatedIntermediate.factor D R J
    (quotientEquivAt P e c hc J hNJ q) (quotientEquivAt P e c hc J hNJ r)

theorem lowerFactor_normalized : IsNormalized (lowerFactor P e c hc J hNJ) := by
  constructor
  · intro q
    simpa only [lowerFactor, map_one] using (AssociatedIntermediate.factor_normalized D R J).1
      (quotientEquivAt P e c hc J hNJ q)
  · intro q
    simpa only [lowerFactor, map_one] using (AssociatedIntermediate.factor_normalized D R J).2
      (quotientEquivAt P e c hc J hNJ q)

theorem lower_hasFactor : HasMatrixFactor
    (fun u v => lowerFactor P e c hc J hNJ (QuotientGroup.mk' MJ u) (QuotientGroup.mk' MJ v))
    (fun u => (AssociatedIntermediate.lower D R S J u :
      Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure)) :=
  AssociatedIntermediate.lower_factor D R S J

theorem lower_normal_matrix (n : MJ) :
    (matrixUnitMap coefficientInclusion (AssociatedIntermediate.lower D R S J (n : UJ)) :
      Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) ℂ) =
        LinearMap.toMatrixAlgEquiv' (lowerNormal P e c hc J hNJ n) :=
  associated_lower_normal_matrix P D (data_embed_range P e c hc)
    (lowerIntersectionEquiv P c J hNJ n)

def lowerExtension : Extension MJ (lowerNormal P e c hc J hNJ) :=
  MatrixCliffordExtension.ofMappedMatrices coefficientInclusion (lowerNormal P e c hc J hNJ)
    (lowerFactor P e c hc J hNJ) (AssociatedIntermediate.lower D R S J)
    (lowerFactor_normalized P e c hc J hNJ) (lower_hasFactor P e c hc J hNJ)
    (lower_normal_matrix P e c hc J hNJ)

theorem factors_compatible (q r : J ⧸ NJ) :
    (lowerExtension P e c hc J hNJ).factor ((quotientEquivAt P e c hc J hNJ).symm q)
      ((quotientEquivAt P e c hc J hNJ).symm r) = (upperExtension P e c hc J hNJ).factor q r := by
  change unitMap coefficientInclusion (AssociatedIntermediate.factor D R J
      (quotientEquivAt P e c hc J hNJ ((quotientEquivAt P e c hc J hNJ).symm q))
      (quotientEquivAt P e c hc J hNJ ((quotientEquivAt P e c hc J hNJ).symm r))) =
    unitMap coefficientInclusion (AssociatedIntermediate.factor D R J q r)
  simp only [MulEquiv.apply_symm_apply]

theorem upper_normal_character_eq :
    ParameterRealization.normalCharacter (ρ := upperNormal P e c hc J hNJ) =
      Irr.ofOrdinary (upperCharacter (theta := theta) e J hNJ) := by
  apply Irr.ext
  intro n
  exact (congrFun (ParameterRealization.normalCharacter_coe (ρ := upperNormal P e c hc J hNJ)) n).trans
    (congrFun (upperNormal_character P e c hc J hNJ) n)

theorem lower_normal_character_eq :
    ParameterRealization.normalCharacter (ρ := lowerNormal P e c hc J hNJ) =
      Irr.ofOrdinary (lowerCharacter P e c hc J hNJ) := by
  apply Irr.ext
  intro n
  exact (congrFun (ParameterRealization.normalCharacter_coe (ρ := lowerNormal P e c hc J hNJ)) n).trans
    (congrFun (lowerNormal_character P e c hc J hNJ) n)

abbrev UpperCharacters := IrrAbove (NJ).subtype (Irr.ofOrdinary (upperCharacter (theta := theta) e J hNJ))
abbrev LowerCharacters := IrrAbove (MJ).subtype (Irr.ofOrdinary (lowerCharacter P e c hc J hNJ))

/-- A genuine bijection for every J, constructed from the same fixed associated projective pair. -/
def characterEquiv : UpperCharacters (theta := theta) e J hNJ ≃ LowerCharacters P e c hc J hNJ :=
  (IrrAbove.congrNormal (upper_normal_character_eq P e c hc J hNJ)).symm.trans
    ((pairedCharacterEquiv (quotientEquivAt P e c hc J hNJ).symm
      (factors_compatible P e c hc J hNJ)).trans
      (IrrAbove.congrNormal (lower_normal_character_eq P e c hc J hNJ)))

def upperParameterCharacter (B : ParameterRealization (upperExtension P e c hc J hNJ)) :
    UpperCharacters (theta := theta) e J hNJ :=
  IrrAbove.congrNormal (upper_normal_character_eq P e c hc J hNJ) B.toIrrAbove

def lowerParameterCharacter (B : ParameterRealization (upperExtension P e c hc J hNJ)) :
    LowerCharacters P e c hc J hNJ :=
  IrrAbove.congrNormal (lower_normal_character_eq P e c hc J hNJ)
    (B.across (quotientEquivAt P e c hc J hNJ).symm (factors_compatible P e c hc J hNJ)).toIrrAbove

theorem characterEquiv_parameter (B : ParameterRealization (upperExtension P e c hc J hNJ)) :
    characterEquiv P e c hc J hNJ (upperParameterCharacter P e c hc J hNJ B) =
      lowerParameterCharacter P e c hc J hNJ B := by
  unfold characterEquiv upperParameterCharacter lowerParameterCharacter
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, pairedCharacterEquiv_parameter]

@[simp] theorem upperParameterCharacter_apply (B : ParameterRealization (upperExtension P e c hc J hNJ)) (v : J) :
    (upperParameterCharacter P e c hc J hNJ B).val v = B.parameter.tensorRepresentation.character v :=
  B.toIrrAbove_apply v

@[simp] theorem lowerParameterCharacter_apply (B : ParameterRealization (upperExtension P e c hc J hNJ)) (u : UJ) :
    (lowerParameterCharacter P e c hc J hNJ B).val u =
      (B.parameter.across (quotientEquivAt P e c hc J hNJ).symm
        (factors_compatible P e c hc J hNJ)).tensorRepresentation.character u :=
  (B.across (quotientEquivAt P e c hc J hNJ).symm (factors_compatible P e c hc J hNJ)).toIrrAbove_apply u

end Feit.MatchedIntermediateClifford
