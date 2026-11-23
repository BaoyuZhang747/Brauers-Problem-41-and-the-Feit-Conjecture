import Feit.DeterminantScalarTorusR5
import Feit.LinearDeterminantRestrictionR4
import Feit.UnitaryDeterminantRestrictionR4

/-!
# Genuine determinant characters in the actual degree-one torus coordinates

Pullback along the literal scalar embeddings identifies the characters acting
on finite dual labels with genuine determinant lines on GL and GU. The same
actual selftwist counts and constituent inertia from R4 are expressed in
these coordinates. No full character-formula covariance, label injectivity,
or parameter selftwist condition is assumed.
-/

noncomputable section
namespace Feit.DeterminantTorusCharactersR5
open DeterminantScalarTorusR5 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredUnitaryScalarCentralizerR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3 StandardUnitaryDeterminantQuotientR3

section Generic
variable {A T G : Type} [Group A] [Group T] [Group G]
  (δ : G →* A) (e : A ≃* T)

/-- Pullback of genuine scalar characters through the actual scalar equivalence. -/
def scalarCharacters : (T →* ℂˣ) ≃* (A →* ℂˣ) :=
  e.symm.monoidHomCongrLeft

@[simp] theorem scalarCharacters_apply (ell : T →* ℂˣ) (a : A) :
    scalarCharacters e ell a = ell (e a) := rfl

def determinantLine (ell : T →* ℂˣ) : G →* ℂˣ :=
  ell.comp (e.toMonoidHom.comp δ)

@[simp] theorem determinantLine_apply (ell : T →* ℂˣ) (g : G) :
    determinantLine δ e ell g = ell (e (δ g)) := rfl

theorem determinantLine_eq_pullback (ell : T →* ℂˣ) :
    determinantLine δ e ell = (scalarCharacters e ell).comp δ := rfl

def selftwistsEquiv (χ : Irr G) :
    {ell : T →* ℂˣ // χ.twist (determinantLine δ e ell) = χ} ≃
      {ell : A →* ℂˣ // χ.twist (ell.comp δ) = χ} where
  toFun ell := ⟨scalarCharacters e ell.val, ell.property⟩
  invFun ell := ⟨(scalarCharacters e).symm ell.val, by
    rw [determinantLine_eq_pullback, MulEquiv.apply_symm_apply]
    exact ell.property⟩
  left_inv ell := Subtype.ext ((scalarCharacters e).symm_apply_apply ell.val)
  right_inv ell := Subtype.ext ((scalarCharacters e).apply_symm_apply ell.val)

end Generic

section Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

local notation "GL" => (Matrix I I F)ˣ
local notation "SL" => Matrix.SpecialLinearGroup I F
local notation "δ" => (Matrix.GeneralLinearGroup.det : GL →* Fˣ)
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)

def linearCharactersEquiv :
    (fixedTorus (scalarFrobenius F L) 1 →* ℂˣ) ≃* (Fˣ →* ℂˣ) :=
  scalarCharacters (linearUnitsEquiv F L)

def linearLine (ell : fixedTorus (scalarFrobenius F L) 1 →* ℂˣ) : GL →* ℂˣ :=
  determinantLine δ (linearUnitsEquiv F L) ell

@[simp] theorem linearLine_apply
    (ell : fixedTorus (scalarFrobenius F L) 1 →* ℂˣ) (g : GL) :
    linearLine F L I ell g = ell (linearUnitsEquiv F L (δ g)) := rfl

theorem linear_twist_apply (χ : Irr GL)
    (ell : fixedTorus (scalarFrobenius F L) 1 →* ℂˣ) (g : GL) :
    χ.twist (linearLine F L I ell) g =
      (ell (linearUnitsEquiv F L (δ g)) : ℂ) * χ g :=
  Irr.twist_apply χ (linearLine F L I ell) g

theorem linear_constituents_card (χ : Irr GL) :
    Nat.card {θ : Irr SL // Irr.LiesAbove j θ χ} =
      Nat.card {ell : fixedTorus (scalarFrobenius F L) 1 →* ℂˣ //
        χ.twist (linearLine F L I ell) = χ} := by
  rw [LinearDeterminantRestrictionR4.constituents_card F I χ]
  exact (Nat.card_congr (selftwistsEquiv δ (linearUnitsEquiv F L) χ)).symm

theorem linear_mem_inertia_iff (χ : Irr GL) (θ : Irr SL)
    (hθ : Irr.LiesAbove j θ χ) (g : GL) :
    g ∈ LinearDeterminantRestrictionR4.inertia F I θ ↔
      ∀ ell : fixedTorus (scalarFrobenius F L) 1 →* ℂˣ,
        χ.twist (linearLine F L I ell) = χ →
          ell (linearUnitsEquiv F L (δ g)) = 1 := by
  rw [LinearDeterminantRestrictionR4.mem_inertia_iff F I χ θ hθ g]
  constructor
  · intro h ell hell
    exact h (linearCharactersEquiv F L ell) hell
  · intro h ell hell
    let k := (linearCharactersEquiv F L).symm ell
    have hk : χ.twist (linearLine F L I k) = χ := by
      change χ.twist (((linearCharactersEquiv F L) k).comp δ) = χ
      rw [MulEquiv.apply_symm_apply]
      exact hell
    have hv := h k hk
    change (linearCharactersEquiv F L k) (δ g) = 1 at hv
    simpa only [k, MulEquiv.apply_symm_apply] using hv
end Linear

section Unitary
variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L) (n : ℕ)

local notation "GU" => standardGU F K hquad n
local notation "SU" => standardSU F K hquad n
local notation "δ" => determinantHom F K hquad n
local notation "j" => toGU F K hquad n

local instance : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def unitaryCharactersEquiv :
    (fixedTorus (inverseFrobenius F L) 1 →* ℂˣ) ≃*
      (normOneUnits F K hquad →* ℂˣ) :=
  scalarCharacters (unitaryUnitsEquiv F L K hquad e)

def unitaryLine (ell : fixedTorus (inverseFrobenius F L) 1 →* ℂˣ) : GU →* ℂˣ :=
  determinantLine δ (unitaryUnitsEquiv F L K hquad e) ell

@[simp] theorem unitaryLine_apply
    (ell : fixedTorus (inverseFrobenius F L) 1 →* ℂˣ) (g : GU) :
    unitaryLine F K L hquad e n ell g =
      ell (unitaryUnitsEquiv F L K hquad e (δ g)) := rfl

theorem unitary_twist_apply (χ : Irr GU)
    (ell : fixedTorus (inverseFrobenius F L) 1 →* ℂˣ) (g : GU) :
    χ.twist (unitaryLine F K L hquad e n ell) g =
      (ell (unitaryUnitsEquiv F L K hquad e (δ g)) : ℂ) * χ g :=
  Irr.twist_apply χ (unitaryLine F K L hquad e n ell) g

theorem unitary_constituents_card (hn : 0 < n) (χ : Irr GU) :
    Nat.card {θ : Irr SU // Irr.LiesAbove j θ χ} =
      Nat.card {ell : fixedTorus (inverseFrobenius F L) 1 →* ℂˣ //
        χ.twist (unitaryLine F K L hquad e n ell) = χ} := by
  rw [UnitaryDeterminantRestrictionR4.constituents_card F K hquad n hn χ]
  exact (Nat.card_congr (selftwistsEquiv δ (unitaryUnitsEquiv F L K hquad e) χ)).symm

theorem unitary_mem_inertia_iff (hn : 0 < n) (χ : Irr GU) (θ : Irr SU)
    (hθ : Irr.LiesAbove j θ χ) (g : GU) :
    g ∈ UnitaryDeterminantRestrictionR4.inertia F K hquad n θ ↔
      ∀ ell : fixedTorus (inverseFrobenius F L) 1 →* ℂˣ,
        χ.twist (unitaryLine F K L hquad e n ell) = χ →
          ell (unitaryUnitsEquiv F L K hquad e (δ g)) = 1 := by
  rw [UnitaryDeterminantRestrictionR4.mem_inertia_iff F K hquad n hn χ θ hθ g]
  constructor
  · intro h ell hell
    exact h (unitaryCharactersEquiv F K L hquad e ell) hell
  · intro h ell hell
    let k := (unitaryCharactersEquiv F K L hquad e).symm ell
    have hk : χ.twist (unitaryLine F K L hquad e n k) = χ := by
      change χ.twist (((unitaryCharactersEquiv F K L hquad e) k).comp δ) = χ
      rw [MulEquiv.apply_symm_apply]
      exact hell
    have hv := h k hk
    change (unitaryCharactersEquiv F K L hquad e k) (δ g) = 1 at hv
    simpa only [k, MulEquiv.apply_symm_apply] using hv
end Unitary
end Feit.DeterminantTorusCharactersR5
