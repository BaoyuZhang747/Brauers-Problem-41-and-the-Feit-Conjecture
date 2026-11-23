import Feit.UniversalCentralQuotient
import Feit.UniversalSemidirectPullback
import Feit.CyclotomicMatchedPullback

/-!
# The full universal-cover pullback of a matched pair

Round08 `parts/central_quotients.tex`, `elem:universal-pullback`.
The semidirect group, embedded cover, inverse-image lower subgroup, ordinary
inflations, coefficient representations, shared centralizer scalar, and
simultaneous returns are all constructed. The source universal cover is the
only universal-cover input; its universal property over the intermediate
central quotient is proved in `UniversalCentralQuotient`.
-/

noncomputable section
namespace Feit.UniversalPullbackMatchedPair

open UniversalSemidirectPullback MatchedSurjectivePullback

universe u
variable {E U : Type u} [Group E] [Group U]
  (N H : Subgroup E) [N.Normal] (C : UniversalPerfectCentralCover U N)

theorem normal_le : normalSubgroup N C ≤ N.comap (projection N C) := by
  rintro x ⟨t, rfl⟩
  change projection N C (SemidirectProduct.inl t) ∈ N
  simp

theorem normal_surjective : Function.Surjective
    (normalMap (projection N C) (normalSubgroup N C) N (normal_le N C)) :=
  normalMap_surjective _ _ _ _ (normalSubgroup_map N C)

variable [Finite E] [Finite U]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A)

/-- The actual inflated upper ordinary character on the embedded cover. -/
def theta : OrdinaryIrreducibleCharacter (normalSubgroup N C) :=
  CyclotomicMatchedPullback.theta (projection N C) (normalSubgroup N C)
    (normal_le N C) (normal_surjective N C) (θ := θ)

omit [Finite E] [Finite U] in
@[simp] theorem theta_character (t : U) :
    (theta N C (θ := θ)).character (normalEquiv N C t) = θ.character (C.projection t) := by
  change θ.character (normalMap (projection N C) (normalSubgroup N C) N
    (normal_le N C) (normalEquiv N C t)) = _
  congr 1
  apply Subtype.ext
  exact projection_inl N C t

@[simp] theorem theta_field : (theta N C (θ := θ)).field = θ.field :=
  CyclotomicMatchedPullback.theta_field _ _ _ _

/-- Full matched data after pullback through the actual semidirect projection. -/
def ofCover : CyclotomicMatchedPairData (normalSubgroup N C) (lowerSubgroup N C H)
    (theta N C (θ := θ)) (conjugationImage (normalSubgroup N C)) :=
  CyclotomicMatchedPullback.matchedPair (projection N C) (normalSubgroup N C)
    (normal_le N C) P (normal_surjective N C)

@[simp] theorem ofCover_upper :
    (ofCover N H C P).upper = P.upper.comp (projection N C) := rfl

@[simp] theorem ofCover_lower :
    (ofCover N H C P).lower = P.lower.comp (lowerMap (projection N C) H) := rfl

@[simp] theorem ofCover_alpha_field : (ofCover N H C P).alpha.field = P.alpha.field :=
  CyclotomicMatchedPullback.matchedPair_alpha_field _ _ _ _ _

/-- The lower normal character is literally inflated from the old intersection. -/
theorem ofCover_alpha_character (m : (normalSubgroup N C ⊓ lowerSubgroup N C H :
    Subgroup (Ambient N C))) :
    (ofCover N H C P).alpha.character m =
      P.alpha.character (intersectionMap (projection N C) (normalSubgroup N C) N H
        (normal_le N C) m) := rfl

/-- The constructed common return retains both original invertible matrices. -/
def coefficientReturn (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    CyclotomicCommonReturn (normalSubgroup N C) (lowerSubgroup N C H)
      (ofCover N H C P).upper (ofCover N H C P).lower σ :=
  CyclotomicMatchedPullback.coefficientReturn (projection N C) (normalSubgroup N C)
    (normal_le N C) (P.coefficientReturn σ hσ)

@[simp] theorem coefficientReturn_upperConjugator
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    (coefficientReturn N H C P σ hσ).upperConjugator =
      (P.coefficientReturn σ hσ).upperConjugator := rfl

@[simp] theorem coefficientReturn_lowerConjugator
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    (coefficientReturn N H C P σ hσ).lowerConjugator =
      (P.coefficientReturn σ hσ).lowerConjugator := rfl

omit [Finite E] [Finite U] in
theorem lower_index :
    (normalSubgroup N C ⊓ lowerSubgroup N C H).relIndex (normalSubgroup N C) =
      (N ⊓ H).relIndex N := normal_intersection_index N C H

include P in
omit [Finite U] in
theorem lower_index_gt_one :
    1 < (normalSubgroup N C ⊓ lowerSubgroup N C H).relIndex (normalSubgroup N C) := by
  rw [lower_index]
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  intro h
  exact (not_le_of_gt P.geometry.lower_proper) (Subgroup.relIndex_eq_one.mp h)

section SimpleCover

variable {S : Type u} [Group S] [Finite S] [IsSimpleGroup S]
  (C₀ : UniversalPerfectCentralCover U S)
  (hna : ∃ x y : S, x * y ≠ y * x)
  (π : U →* N) (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center U)

/-- `elem:universal-pullback`, with the original universal cover of the
nonabelian simple group and the original central quotient as its inputs. -/
def matchedPair :=
  ofCover N H (C₀.overSimpleCentralQuotient hna π hπ hc) P

omit [Finite E] [Finite U] in
/-- The upper ordinary character is exactly inflation through the given `π`. -/
theorem matchedPair_theta_character (t : U) :
    (theta N (C₀.overSimpleCentralQuotient hna π hπ hc) (θ := θ)).character
      (normalEquiv N (C₀.overSimpleCentralQuotient hna π hπ hc) t) =
      θ.character (π t) := theta_character _ _ _

omit [Finite E] [Finite U] in
/-- The full centralizer equality for the actual group in the source result. -/
theorem matchedPair_centralizer :
    let D := C₀.overSimpleCentralQuotient hna π hπ hc
    Subgroup.centralizer (normalSubgroup N D) =
      (Subgroup.centralizer (N : Set E)).comap (projection N D) :=
  centralizer_eq _ _

omit [Finite E] [Finite U] in
/-- The ambient group induces exactly the uniquely lifted old automorphisms. -/
theorem matchedPair_action_image :
    let D := C₀.overSimpleCentralQuotient hna π hπ hc
    (conjugationImage (normalSubgroup N D)).map
      (MulAut.congr (normalEquiv N D).symm).toMonoidHom =
      (conjugationImage N).map D.automorphismLift :=
  conjugationImage_transport _ _

end SimpleCover
end Feit.UniversalPullbackMatchedPair
