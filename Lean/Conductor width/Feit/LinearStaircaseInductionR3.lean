import Feit.EmbeddedHeisenbergInductionR3
import Feit.SourceLinearStaircaseHeisenbergR3
import Feit.UnipotentCharacterCoordinatesR3

/-! Exact normalized induction for centered strings in the actual GL and SL
matrix groups. The same constructed eta and theta are used; determinant-one
membership and the image equivalences are proved. This finite matrix result
does not assert the algebraic GGGR identification. -/

noncomputable section
namespace Feit.LinearStaircaseInductionR3
open CenteredUnipotentHeisenbergR2 CenteredUnipotentCharacterValuesR2
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (K : Type*) [Field K] [Finite K]
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev generalLinear :=  (Matrix (Index lengths) (Index lengths) K)ˣ
abbrev SL := Matrix.SpecialLinearGroup (Index lengths) K

def glNormal : Subgroup (generalLinear K lengths) :=
  FiniteHeisenbergInductionR3.ambientNormal (upper K lengths) (normal K lengths)

def glTheta : glNormal K lengths →* ℂˣ :=
  FiniteHeisenbergInductionR3.ambientLine (upper K lengths) (normal K lengths) (theta K lengths p)

theorem gl_induced (g : generalLinear K lengths) :
    inducedCharacterFunction (upper K lengths) (eta K lengths p) g =
      (Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (glNormal K lengths) (fun n => (glTheta K lengths p n : ℂ)) g := by
  have h := FiniteHeisenbergInductionR3.induced (upper K lengths) (normal K lengths)
    (theta K lengths p) (theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p) g
  change inducedCharacterFunction (upper K lengths) (eta K lengths p) g =
    ((eta K lengths p).degree : ℂ)⁻¹ *
      inducedCharacterFunction (glNormal K lengths) (fun n => (glTheta K lengths p n : ℂ)) g at h
  simpa only [eta_degree, Nat.cast_pow] using h

def slInclusion : upper K lengths →* SL K lengths :=
  WeightedUnipotentSpecialLinearR2.toSpecialLinear (weights lengths) 1 (by decide)

omit [Finite K] in
theorem slInclusion_injective : Function.Injective (slInclusion K lengths) :=
  WeightedUnipotentSpecialLinearR2.toSpecialLinear_injective (weights lengths) 1 (by decide)

abbrev slUpper : Subgroup (SL K lengths) := (slInclusion K lengths).range

def slEta : Irr (slUpper K lengths) :=
  UnipotentCharacterCoordinatesR3.specialLinearCharacter (weights lengths) 1 (by decide) (eta K lengths p)

def slNormal : Subgroup (SL K lengths) :=
  EmbeddedHeisenbergInductionR3.ambientNormal (slInclusion K lengths) (slInclusion_injective K lengths)
    (normal K lengths)

def slTheta : slNormal K lengths →* ℂˣ :=
  EmbeddedHeisenbergInductionR3.ambientTheta (slInclusion K lengths) (slInclusion_injective K lengths)
    (normal K lengths) (theta K lengths p)

theorem slNormal_eq : slNormal K lengths = (normal K lengths).map (slInclusion K lengths) :=
  EmbeddedHeisenbergInductionR3.ambientNormal_eq _ _ _

theorem slEta_degree : (slEta K lengths p).degree =
    Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) := by
  exact (UnipotentCharacterCoordinatesR3.specialLinearCharacter_degree
    (weights lengths) 1 (by decide) (eta K lengths p)).trans (eta_degree K lengths p)

theorem slEta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    (slEta K lengths p).field = cyclotomicField p := by
  exact (UnipotentCharacterCoordinatesR3.specialLinearCharacter_field
    (weights lengths) 1 (by decide) (eta K lengths p)).trans (eta_field K lengths p hsupport)

theorem sl_induced (g : SL K lengths) :
    inducedCharacterFunction (slUpper K lengths) (slEta K lengths p) g =
      (Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (slNormal K lengths) (fun n => (slTheta K lengths p n : ℂ)) g := by
  have h := EmbeddedHeisenbergInductionR3.induced (slInclusion K lengths)
    (slInclusion_injective K lengths) (normal K lengths) (theta K lengths p)
    (theta_invariant K lengths p) (commutator_mem_normal K lengths) (theta_radical K lengths p) g
  change inducedCharacterFunction (slUpper K lengths) (slEta K lengths p) g =
    ((eta K lengths p).degree : ℂ)⁻¹ *
      inducedCharacterFunction (slNormal K lengths) (fun n => (slTheta K lengths p n : ℂ)) g at h
  simpa only [eta_degree, Nat.cast_pow] using h

local instance : Fintype (generalLinear K lengths) := Fintype.ofFinite _
local instance : Fintype (SL K lengths) := Fintype.ofFinite _

theorem gl_inducedRepresentation_character :
    (finiteInducedRepresentation (upper K lengths) (eta K lengths p).realization.representation).character =
      fun g => (Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (glNormal K lengths) (fun n => (glTheta K lengths p n : ℂ)) g := by
  rw [finiteInducedRepresentation_character]
  change inducedCharacterFunction (upper K lengths) (eta K lengths p).realization.character = _
  rw [Irr.realization_character]
  exact funext (gl_induced K lengths p)

theorem sl_inducedRepresentation_character :
    (finiteInducedRepresentation (slUpper K lengths) (slEta K lengths p).realization.representation).character =
      fun g => (Nat.card K ^ (Module.finrank K (grade K (weights lengths) 1) / 2) : ℂ)⁻¹ *
        inducedCharacterFunction (slNormal K lengths) (fun n => (slTheta K lengths p n : ℂ)) g := by
  rw [finiteInducedRepresentation_character]
  change inducedCharacterFunction (slUpper K lengths) (slEta K lengths p).realization.character = _
  rw [Irr.realization_character]
  exact funext (sl_induced K lengths p)

end Feit.LinearStaircaseInductionR3
