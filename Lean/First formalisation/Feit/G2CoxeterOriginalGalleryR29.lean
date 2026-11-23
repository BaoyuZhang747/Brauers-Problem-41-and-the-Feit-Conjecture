import Feit.G2CoxeterGalleryPairPowerR29
import Feit.EndomorphismFixedPeriodR11

/-! The literal algebraic Borel-pair gallery for the original fixed-point
group. The input consists only of relative position, conjugation, and the
exceptional map's root interchange and equivariance. No cohomology operator,
operator period, normalized extension, or coefficient return is supplied. -/
noncomputable section
namespace Feit.G2CoxeterOriginalGalleryR29
open Feit.EndomorphismFixedPeriodR11 Feit.G2CoxeterGalleryPairPowerR29

variable {X B : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)

/-- Geometric data for the actual algebraic Borel points, not finite S/B flags.
The two Boolean labels denote the original simple relative positions s,t. -/
structure Geometry where
  step : Bool → B → B → Prop
  action : fixed sigma (2 * f) →* Function.End B
  gamma : Function.End B
  action_step : ∀ g b x y, step b x y → step b (action g x) (action g y)
  gamma_step : ∀ b x y, step b x y → step (!b) (gamma x) (gamma y)
  gamma_action : ∀ g x, gamma (action g x) =
    action (automorphism sigma (2 * f) hr g) (gamma x)

variable {sigma f hr} (D : Geometry (B := B) sigma f hr)

def frobeniusThree : Function.End B := D.gamma ^ 2

def frobenius : Function.End B := frobeniusThree D ^ f

theorem gamma_pow_action (k : ℕ) (g : fixed sigma (2 * f)) (x : B) :
    (D.gamma ^ k) (D.action g x) =
      D.action ((automorphism sigma (2 * f) hr ^ k) g) ((D.gamma ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change D.gamma ((D.gamma ^ k) (D.action g x)) =
      D.action (automorphism sigma (2 * f) hr
        ((automorphism sigma (2 * f) hr ^ k) g)) (D.gamma ((D.gamma ^ k) x))
    rw [ih, D.gamma_action]

theorem frobenius_action (g : fixed sigma (2 * f)) (x : B) :
    frobenius D (D.action g x) = D.action g (frobenius D x) := by
  have hF : frobenius D = D.gamma ^ (2 * f) := (pow_mul D.gamma 2 f).symm
  rw [hF, gamma_pow_action, automorphism_power]
  rfl

theorem frobenius_gamma : Commute (frobenius D) D.gamma := by
  change Commute ((D.gamma ^ 2) ^ f) D.gamma
  exact ((Commute.refl D.gamma).pow_left 2).pow_left f

theorem frobeniusThree_step (b : Bool) (x y : B) (h : D.step b x y) :
    D.step b (frobeniusThree D x) (frobeniusThree D y) := by
  change D.step b (D.gamma (D.gamma x)) (D.gamma (D.gamma y))
  simpa only [Bool.not_not] using D.gamma_step (!b) (D.gamma x) (D.gamma y)
    (D.gamma_step b x y h)

theorem frobeniusThree_pow_step (k : ℕ) (b : Bool) (x y : B)
    (h : D.step b x y) :
    D.step b ((frobeniusThree D ^ k) x) ((frobeniusThree D ^ k) y) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ']
    exact frobeniusThree_step D b _ _ ih

theorem frobenius_step (b : Bool) (x y : B) (h : D.step b x y) :
    D.step b (frobenius D x) (frobenius D y) :=
  frobeniusThree_pow_step D f b x y h

/-- The actual X_st pair condition: pos(B0,B1)=s and pos(B1,F B0)=t. -/
def Gallery := {z : B × B // D.step false z.1 z.2 ∧
  D.step true z.2 (frobenius D z.1)}

def action : fixed sigma (2 * f) →* Function.End (Gallery D) where
  toFun g z := ⟨(D.action g z.val.1, D.action g z.val.2),
    D.action_step g false _ _ z.property.1, by
      rw [frobenius_action]
      exact D.action_step g true _ _ z.property.2⟩
  map_one' := by
    funext z
    apply Subtype.ext
    change (D.action 1 z.val.1, D.action 1 z.val.2) = z.val
    rw [map_one]
    rfl
  map_mul' g h := by
    funext z
    apply Subtype.ext
    change (D.action (g * h) z.val.1, D.action (g * h) z.val.2) =
      (D.action g (D.action h z.val.1), D.action g (D.action h z.val.2))
    rw [map_mul]
    rfl

/-- The literal full Frobenius on the two entries of X_st. -/
def fullFrobenius : Function.End (Gallery D) := fun z =>
  ⟨(frobenius D z.val.1, frobenius D z.val.2),
    frobenius_step D false _ _ z.property.1,
    frobenius_step D true _ _ z.property.2⟩

/-- The manuscript map T = D_t gamma on the same gallery. -/
def exceptional : Function.End (Gallery D) := fun z =>
  ⟨pairOperator (frobenius D) D.gamma z.val, by
    constructor
    · change D.step false (D.gamma z.val.2) (frobenius D (D.gamma z.val.1))
      have hc : frobenius D (D.gamma z.val.1) = D.gamma (frobenius D z.val.1) :=
        congrFun (frobenius_gamma D).eq z.val.1
      exact Eq.mpr (congrArg (D.step false (D.gamma z.val.2)) hc)
        (D.gamma_step true _ _ z.property.2)
    · change D.step true (frobenius D (D.gamma z.val.1))
        (frobenius D (D.gamma z.val.2))
      exact frobenius_step D true _ _
        (D.gamma_step false _ _ z.property.1)⟩

theorem exceptional_covariance (g : fixed sigma (2 * f)) :
    exceptional D * action D g =
      action D (automorphism sigma (2 * f) hr g) * exceptional D := by
  funext z
  apply Subtype.ext
  change (D.gamma (D.action g z.val.2),
    frobenius D (D.gamma (D.action g z.val.1))) =
    (D.action (automorphism sigma (2 * f) hr g) (D.gamma z.val.2),
      D.action (automorphism sigma (2 * f) hr g) (frobenius D (D.gamma z.val.1)))
  rw [D.gamma_action, D.gamma_action, frobenius_action]

theorem fullFrobenius_pow_val (k : ℕ) (z : Gallery D) :
    ((fullFrobenius D ^ k) z).val = diagonal (frobenius D ^ k) z.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (frobenius D ((fullFrobenius D ^ k) z).val.1,
      frobenius D ((fullFrobenius D ^ k) z).val.2) = _
    rw [ih]
    rfl

theorem exceptional_pow_val (k : ℕ) (z : Gallery D) :
    ((exceptional D ^ k) z).val =
      (pairOperator (frobenius D) D.gamma ^ k) z.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change pairOperator (frobenius D) D.gamma ((exceptional D ^ k) z).val = _
    rw [ih]
    rfl

/-- Restriction of the proved pair-function identity to the actual gallery. -/
theorem exceptional_power : exceptional D ^ (2 * f) = fullFrobenius D ^ (f + 1) := by
  funext z
  apply Subtype.ext
  rw [exceptional_pow_val, fullFrobenius_pow_val,
    pairOperator_pow_two_mul (frobenius D) D.gamma (frobeniusThree D)
      (frobenius_gamma D) rfl f rfl]

end Feit.G2CoxeterOriginalGalleryR29
