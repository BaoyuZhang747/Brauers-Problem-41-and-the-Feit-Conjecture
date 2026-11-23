import Feit.BKNTFiniteCoefficientsR51
import Feit.BKNTRestrictedGeometryR51
import Feit.CoefficientMatrixSchurR2

/-! The same original upper and lower BKNT matrices over a finite coefficient
group on the actual ordinary-inertia quotient. A universe lift changes only
the carrier of that finite group; factor values and both matrices are exact. -/
noncomputable section
namespace Feit.BKNTOriginalFiniteSystemsR51
open BKNT BKNTOrdinaryInertiaR51 ProjectiveMatrixDuality

universe u
variable {G : Type u} [Group G] [Finite G]
  {N H : Subgroup G} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N}
  {φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)}
  (D : GaloisDominance N H θ φ)

abbrev Normal := BKNTRestrictedGeometryR51.normal N θ
abbrev Lower := BKNTRestrictedGeometryR51.lower N H θ
abbrev Coefficients := ULift.{u} (BKNTFiniteCoefficientsR51.Coefficients D.upper)

def factor : NormalizedCentralCocycle ((inertia N θ) ⧸ Normal (N := N) (θ := θ))
    (Coefficients D) where
  toFun q r := ⟨BKNTFiniteCoefficientsR51.finiteFactor D.upper q r⟩
  one_left q := congrArg ULift.up ((BKNTFiniteCoefficientsR51.finiteFactor D.upper).one_left q)
  one_right q := congrArg ULift.up ((BKNTFiniteCoefficientsR51.finiteFactor D.upper).one_right q)
  cocycle q r s := congrArg ULift.up ((BKNTFiniteCoefficientsR51.finiteFactor D.upper).cocycle q r s)

def coefficientInclusion : Coefficients D →* cyclotomicClosureˣ where
  toFun z := BKNTFiniteCoefficientsR51.coefficientInclusion D.upper z.down
  map_one' := rfl
  map_mul' _ _ := rfl

theorem factor_apply (g h : inertia N θ) :
    coefficientInclusion D (factor D (QuotientGroup.mk' Normal g)
      (QuotientGroup.mk' Normal h)) = D.upper.factor g.val h.val :=
  BKNTFiniteCoefficientsR51.finiteFactor_apply D.upper g h

def upper (g : inertia N θ) :
    (Matrix (Fin D.upper.degree) (Fin D.upper.degree) cyclotomicClosure)ˣ :=
  D.upper.matrix g.val

def lower (k : Lower (N := N) (H := H) (θ := θ)) :
    (Matrix (Fin D.lower.degree) (Fin D.lower.degree) cyclotomicClosure)ˣ :=
  D.lower.matrix ⟨k.val.val, k.property⟩

theorem upper_one : upper D 1 = 1 := D.upper.one
theorem lower_one : lower D 1 = 1 := D.lower.one

theorem upper_multiplication (g h : inertia N θ) :
    upper D g * upper D h =
      scalar (coefficientInclusion D (factor D (QuotientGroup.mk' Normal g)
        (QuotientGroup.mk' Normal h))) * upper D (g * h) := by
  apply Units.ext
  simp only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul, factor_apply]
  exact D.upper.multiplication g.val h.val
    ((mem_inertia_iff N θ g.val).mp g.property)
    ((mem_inertia_iff N θ h.val).mp h.property)

theorem lower_multiplication (g h : Lower (N := N) (H := H) (θ := θ)) :
    lower D g * lower D h =
      scalar (coefficientInclusion D (factor D (QuotientGroup.mk' Normal g.val)
        (QuotientGroup.mk' Normal h.val))) * lower D (g * h) := by
  have hg : Inertia (N.subgroupOf H) φ (⟨g.val.val, g.property⟩ : H) :=
    (D.stabilizers ⟨g.val.val, g.property⟩ 1).mp
      ((mem_inertia_iff N θ g.val.val).mp g.val.property)
  have hh : Inertia (N.subgroupOf H) φ (⟨h.val.val, h.property⟩ : H) :=
    (D.stabilizers ⟨h.val.val, h.property⟩ 1).mp
      ((mem_inertia_iff N θ h.val.val).mp h.val.property)
  apply Units.ext
  simp only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul, factor_apply]
  rw [D.factor_agree ⟨g.val.val, g.property⟩ ⟨h.val.val, h.property⟩ hg hh]
  exact D.lower.multiplication ⟨g.val.val, g.property⟩ ⟨h.val.val, h.property⟩ hg hh

theorem upper_affords (n : Normal (N := N) (θ := θ)) :
    ((Matrix.trace (upper D n.val : Matrix (Fin D.upper.degree) (Fin D.upper.degree) cyclotomicClosure) :
      cyclotomicClosure) : ℂ) =
        (BKNTRestrictedGeometryR51.normalCharacter (N := N) (θ := θ)).character n := by
  have he := BKNTRestrictedGeometryR51.normalCharacter_affords φ D n
  exact congrArg (fun a : cyclotomicClosure => (a : ℂ)) he

theorem lower_affords (m : (Normal (N := N) (θ := θ) ⊓ Lower (N := N) (H := H) (θ := θ) :
    Subgroup (inertia N θ))) :
    ((Matrix.trace (lower D ⟨m.val, m.property.2⟩ : Matrix (Fin D.lower.degree) (Fin D.lower.degree) cyclotomicClosure) :
      cyclotomicClosure) : ℂ) = (BKNTRestrictedGeometryR51.lowerCharacter φ).character m := by
  have he := BKNTRestrictedGeometryR51.lowerCharacter_affords φ D m
  exact congrArg (fun a : cyclotomicClosure => (a : ℂ)) he

end Feit.BKNTOriginalFiniteSystemsR51

run_cmd do
  for n in [``Feit.BKNTOriginalFiniteSystemsR51.factor_apply,
      ``Feit.BKNTOriginalFiniteSystemsR51.upper_one,
      ``Feit.BKNTOriginalFiniteSystemsR51.lower_one,
      ``Feit.BKNTOriginalFiniteSystemsR51.upper_multiplication,
      ``Feit.BKNTOriginalFiniteSystemsR51.lower_multiplication,
      ``Feit.BKNTOriginalFiniteSystemsR51.upper_affords,
      ``Feit.BKNTOriginalFiniteSystemsR51.lower_affords] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
