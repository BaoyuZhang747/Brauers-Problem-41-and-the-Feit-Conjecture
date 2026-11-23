import Feit.BKNTOrdinaryInertiaR51
import Feit.CoefficientMatrixSchurR2

/-! The original common complex central scalar already lies in the original
cyclotomic coefficient field: it is a diagonal entry of the positive-degree
upper matrix. Both matrices retain exactly the same scalar. -/
noncomputable section
namespace Feit.BKNTOriginalCentralScalarR51
open BKNT ProjectiveMatrixDuality

variable {G : Type*} [Group G] [Finite G]
  {N H : Subgroup G} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N}
  {φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)}
  (D : GaloisDominance N H θ φ)

theorem original_same_central_scalar (c : Subgroup.centralizer (N : Set G)) :
    ∃ e : cyclotomicClosureˣ,
      D.upper.matrix c.val = scalar e ∧
      D.lower.matrix ⟨c.val, D.centralizer_le c.property⟩ = scalar e := by
  obtain ⟨z, hP, hQ⟩ := D.central_scalar c
  let i : Fin D.upper.degree := ⟨0, D.upper.positive⟩
  let a : cyclotomicClosure := (D.upper.matrix c.val : Matrix _ _ cyclotomicClosure) i i
  have ha : (a : ℂ) = (z : ℂ) := by
    simpa [a, AssociatedProjective.complexMatrix] using
      congrArg (fun A : Matrix (Fin D.upper.degree) (Fin D.upper.degree) ℂ => A i i) hP
  have ha0 : a ≠ 0 := by
    intro he
    have hz : (z : ℂ) = 0 := by simpa [he] using ha.symm
    exact z.ne_zero hz
  let e : cyclotomicClosureˣ := Units.mk0 a ha0
  have he : Units.map cyclotomicClosure.subtype.toMonoidHom e = z := Units.ext ha
  have hincl : algebraMap cyclotomicClosure ℂ = cyclotomicClosure.subtype := rfl
  refine ⟨e, ?_, ?_⟩
  · apply mapUnits_injective cyclotomicClosure.subtype
    rw [mapUnits_scalar, he]
    apply Units.ext
    simpa only [mapUnits_coe, scalar_coe, AssociatedProjective.complexMatrix, hincl] using hP
  · apply mapUnits_injective cyclotomicClosure.subtype
    rw [mapUnits_scalar, he]
    apply Units.ext
    simpa only [mapUnits_coe, scalar_coe, AssociatedProjective.complexMatrix, hincl] using hQ

end Feit.BKNTOriginalCentralScalarR51

run_cmd do
  match ← Lean.getConstInfo ``Feit.BKNTOriginalCentralScalarR51.original_same_central_scalar with
  | .thmInfo _ => Lean.logInfo "FEIT_EXPORT Feit.BKNTOriginalCentralScalarR51.original_same_central_scalar"
  | _ => throwError "Not a theorem"
