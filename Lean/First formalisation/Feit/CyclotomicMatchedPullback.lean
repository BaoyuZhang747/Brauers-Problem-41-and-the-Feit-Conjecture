import Feit.MatchedSurjectivePullback
import Feit.CyclotomicMatchedConstructor
import Feit.CharacterTransport

/-!
# Actual pullback of a full matched pair

A normal subgroup mapping onto the original normal group suffices. The
coefficient representations are literal compositions. Both ordinary normal
characters are actual surjective pullbacks, so their fields do not change.
The simultaneous return matrices are retained without any new choice.
-/

noncomputable section
namespace Feit.CyclotomicMatchedPullback

open MatchedSurjectivePullback

variable {E Ω : Type*} [Group E] [Group Ω]
  (f : E →* Ω) (L : Subgroup E) [L.Normal]
  {N H : Subgroup Ω} [N.Normal] (hLN : L ≤ N.comap f)

/-- The common quotient return pulls back through the genuine quotient map. -/
def coefficientReturn {r s : ℕ}
    {R : Representation cyclotomicClosure Ω (Fin r → cyclotomicClosure)}
    {S : Representation cyclotomicClosure H (Fin s → cyclotomicClosure)}
    {σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure}
    (Q : CyclotomicCommonReturn N H R S σ) :
    CyclotomicCommonReturn L (H.comap f) (R.comp f) (S.comp (lowerMap f H)) σ where
  returnCharacter := Q.returnCharacter.comp (QuotientGroup.map L N f hLN)
  upperConjugator := Q.upperConjugator
  lowerConjugator := Q.lowerConjugator
  upper_return g := Q.upper_return (f g)
  lower_return h := Q.lower_return (lowerMap f H h)

variable [Finite E] [Finite Ω]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A)
  (hsurj : Function.Surjective (normalMap f L N hLN))

/-- The prescribed upper normal character is inflated along the actual normal map. -/
def theta : OrdinaryIrreducibleCharacter L :=
  θ.pullback (normalMap f L N hLN) hsurj

/-- The prescribed lower normal character is inflated along the actual intersection map. -/
def alpha : OrdinaryIrreducibleCharacter (L ⊓ H.comap f : Subgroup E) :=
  P.alpha.pullback (intersectionMap f L N H hLN)
    (intersectionMap_surjective f L N H hLN hsurj)

@[simp] theorem theta_field : (theta f L hLN hsurj (θ := θ)).field = θ.field :=
  θ.pullback_field _ _

@[simp] theorem alpha_field : (alpha f L hLN P hsurj).field = P.alpha.field :=
  P.alpha.pullback_field _ _

/-- Pullback of all four clauses, with its actual conjugation image. Neither
surjectivity on the ambient group nor a centralizer equality is an input. -/
def matchedPair :
    CyclotomicMatchedPairData L (H.comap f) (theta f L hLN hsurj (θ := θ))
      (conjugationImage L) :=
  cyclotomicMatchedPairOfRepresentations L (H.comap f)
    (theta f L hLN hsurj (θ := θ)) (alpha f L hLN P hsurj)
    (geometry f L N H P.geometry hLN hsurj)
    (P.upper.comp f) (P.lower.comp (lowerMap f H))
    (fun l => P.upper_affords (normalMap f L N hLN l))
    (fun m => P.lower_affords (intersectionMap f L N H hLN m))
    (P.scalarCharacter.comp (centralizerMap f L N hLN hsurj))
    (fun d v => P.upper_scalar (centralizerMap f L N hLN hsurj d) v)
    (fun d v => P.lower_scalar (centralizerMap f L N hLN hsurj d) v)
    (fun σ hσ => by
      have hσ' : FixesFieldInCyclotomicClosure P.alpha.field σ := by
        simpa only [alpha_field] using hσ
      exact ⟨coefficientReturn f L hLN (P.coefficientReturn σ hσ')⟩)

@[simp] theorem matchedPair_upper :
    (matchedPair f L hLN P hsurj).upper = P.upper.comp f := rfl

@[simp] theorem matchedPair_lower :
    (matchedPair f L hLN P hsurj).lower = P.lower.comp (lowerMap f H) := rfl

@[simp] theorem matchedPair_alpha_field :
    (matchedPair f L hLN P hsurj).alpha.field = P.alpha.field :=
  alpha_field f L hLN P hsurj

end Feit.CyclotomicMatchedPullback
