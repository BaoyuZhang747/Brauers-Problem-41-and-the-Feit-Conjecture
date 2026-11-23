import Feit.EmbeddedHeisenbergInductionR3
import Feit.SourceUnitaryStaircaseHeisenbergR3
import Feit.UnipotentCharacterCoordinatesR3

/-! Normalized induction inside the actual signed-form GU and SU matrix
groups. These are literal inclusion images of the constructed filtered groups.
The irreducible and linear characters are transported unchanged, and the
normalizing factor is the proved geometric half-dimension degree. No algebraic
GGGR identification or multiplicity assertion is assumed or concluded. -/

noncomputable section
namespace Feit.UnitaryStaircaseInductionR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3 CenteredUnitaryDegreeFieldR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryNoncentralR3 CenteredUnitaryTransvectionsR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

abbrev GU := unitarySubgroup F K hquad lengths
abbrev SU := specialUnitarySubgroup F K hquad lengths

instance gu_finite : Finite (GU F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

instance su_finite : Finite (SU F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

/-- Literal inclusion into the unitary group for the same signed form. -/
def guInclusion : upper F K hquad lengths →* GU F K hquad lengths where
  toFun u := ⟨u.val, u.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem guInclusion_injective : Function.Injective (guInclusion F K hquad lengths) := by
  intro u v h
  apply Subtype.ext
  exact congrArg (fun x : GU F K hquad lengths => x.val) h

abbrev guUpper : Subgroup (GU F K hquad lengths) := (guInclusion F K hquad lengths).range

def suInclusion : upper F K hquad lengths →* SU F K hquad lengths :=
  toSpecialUnitary F K hquad lengths 1 (by decide)

theorem suInclusion_injective : Function.Injective (suInclusion F K hquad lengths) :=
  toSpecialUnitary_injective F K hquad lengths 1 (by decide)

abbrev suUpper : Subgroup (SU F K hquad lengths) := (suInclusion F K hquad lengths).range

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def guEta : Irr (guUpper F K hquad lengths) :=
  VirtualFiberProduct.pullbackIrr
    (EmbeddedHeisenbergInductionR3.upperEquiv (guInclusion F K hquad lengths)
      (guInclusion_injective F K hquad lengths)).symm (eta F K hquad lengths p)

def suEta : Irr (suUpper F K hquad lengths) :=
  UnipotentCharacterCoordinatesR3.specialUnitaryCharacter F K hquad lengths 1 (by decide)
    (eta F K hquad lengths p)

def guNormal : Subgroup (GU F K hquad lengths) :=
  EmbeddedHeisenbergInductionR3.ambientNormal (guInclusion F K hquad lengths)
    (guInclusion_injective F K hquad lengths) (normal F K hquad lengths)

def suNormal : Subgroup (SU F K hquad lengths) :=
  EmbeddedHeisenbergInductionR3.ambientNormal (suInclusion F K hquad lengths)
    (suInclusion_injective F K hquad lengths) (normal F K hquad lengths)

def guTheta : guNormal F K hquad lengths →* ℂˣ :=
  EmbeddedHeisenbergInductionR3.ambientTheta (guInclusion F K hquad lengths)
    (guInclusion_injective F K hquad lengths) (normal F K hquad lengths) (theta F K hquad lengths p)

def suTheta : suNormal F K hquad lengths →* ℂˣ :=
  EmbeddedHeisenbergInductionR3.ambientTheta (suInclusion F K hquad lengths)
    (suInclusion_injective F K hquad lengths) (normal F K hquad lengths) (theta F K hquad lengths p)

theorem guNormal_eq : guNormal F K hquad lengths =
    (normal F K hquad lengths).map (guInclusion F K hquad lengths) :=
  EmbeddedHeisenbergInductionR3.ambientNormal_eq _ _ _

theorem suNormal_eq : suNormal F K hquad lengths =
    (normal F K hquad lengths).map (suInclusion F K hquad lengths) :=
  EmbeddedHeisenbergInductionR3.ambientNormal_eq _ _ _

theorem guEta_degree : (guEta F K hquad lengths p).degree =
    Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) := by
  exact (VirtualFiberProduct.pullbackIrr_degree _ (eta F K hquad lengths p)).trans
    (eta_degree F K hquad lengths p)

theorem suEta_degree : (suEta F K hquad lengths p).degree =
    Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) := by
  exact (UnipotentCharacterCoordinatesR3.specialUnitaryCharacter_degree
    F K hquad lengths 1 (by decide) (eta F K hquad lengths p)).trans
      (eta_degree F K hquad lengths p)

theorem guEta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (guEta F K hquad lengths p).field = cyclotomicField p := by
  exact (VirtualCentralizer.pullbackIrr_field _ (eta F K hquad lengths p)).trans
    (eta_field F K hquad lengths p hsupport)

theorem suEta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (suEta F K hquad lengths p).field = cyclotomicField p := by
  exact (UnipotentCharacterCoordinatesR3.specialUnitaryCharacter_field
    F K hquad lengths 1 (by decide) (eta F K hquad lengths p)).trans
      (eta_field F K hquad lengths p hsupport)

theorem gu_induced (g : GU F K hquad lengths) :
    inducedCharacterFunction (guUpper F K hquad lengths) (guEta F K hquad lengths p) g =
      (Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (guNormal F K hquad lengths)
          (fun n => (guTheta F K hquad lengths p n : ℂ)) g := by
  have h := EmbeddedHeisenbergInductionR3.induced (guInclusion F K hquad lengths)
    (guInclusion_injective F K hquad lengths) (normal F K hquad lengths) (theta F K hquad lengths p)
    (theta_invariant F K hquad lengths p) (commutator_mem_normal F K hquad lengths)
    (theta_radical F K hquad lengths p) g
  change inducedCharacterFunction (guUpper F K hquad lengths) (guEta F K hquad lengths p) g =
    ((eta F K hquad lengths p).degree : ℂ)⁻¹ *
      inducedCharacterFunction (guNormal F K hquad lengths)
        (fun n => (guTheta F K hquad lengths p n : ℂ)) g at h
  simpa only [eta_degree, Nat.cast_pow] using h

theorem su_induced (g : SU F K hquad lengths) :
    inducedCharacterFunction (suUpper F K hquad lengths) (suEta F K hquad lengths p) g =
      (Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (suNormal F K hquad lengths)
          (fun n => (suTheta F K hquad lengths p n : ℂ)) g := by
  have h := EmbeddedHeisenbergInductionR3.induced (suInclusion F K hquad lengths)
    (suInclusion_injective F K hquad lengths) (normal F K hquad lengths) (theta F K hquad lengths p)
    (theta_invariant F K hquad lengths p) (commutator_mem_normal F K hquad lengths)
    (theta_radical F K hquad lengths p) g
  change inducedCharacterFunction (suUpper F K hquad lengths) (suEta F K hquad lengths p) g =
    ((eta F K hquad lengths p).degree : ℂ)⁻¹ *
      inducedCharacterFunction (suNormal F K hquad lengths)
        (fun n => (suTheta F K hquad lengths p n : ℂ)) g at h
  simpa only [eta_degree, Nat.cast_pow] using h

local instance : Fintype (GU F K hquad lengths) := Fintype.ofFinite _
local instance : Fintype (SU F K hquad lengths) := Fintype.ofFinite _

theorem gu_inducedRepresentation_character :
    (finiteInducedRepresentation (guUpper F K hquad lengths)
      (guEta F K hquad lengths p).realization.representation).character =
      fun g => (Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (guNormal F K hquad lengths)
          (fun n => (guTheta F K hquad lengths p n : ℂ)) g := by
  rw [finiteInducedRepresentation_character]
  change inducedCharacterFunction (guUpper F K hquad lengths)
    (guEta F K hquad lengths p).realization.character = _
  rw [Irr.realization_character]
  exact funext (gu_induced F K hquad lengths p)

theorem su_inducedRepresentation_character :
    (finiteInducedRepresentation (suUpper F K hquad lengths)
      (suEta F K hquad lengths p).realization.representation).character =
      fun g => (Nat.card F ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (suNormal F K hquad lengths)
          (fun n => (suTheta F K hquad lengths p n : ℂ)) g := by
  rw [finiteInducedRepresentation_character]
  change inducedCharacterFunction (suUpper F K hquad lengths)
    (suEta F K hquad lengths p).realization.character = _
  rw [Irr.realization_character]
  exact funext (su_induced F K hquad lengths p)

end Feit.UnitaryStaircaseInductionR3
