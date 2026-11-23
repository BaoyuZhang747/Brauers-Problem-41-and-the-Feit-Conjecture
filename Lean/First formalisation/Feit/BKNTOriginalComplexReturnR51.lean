import Feit.BKNTOriginalReturnCochainR51
import Feit.BKNTRestrictedGeometryR51

/-! Apply the literal h=1 BKNT comparison return to the same upper and lower
ordinary inertia systems. The single quotient cochain is constructed from
the original common complex function and used on BOTH original matrices. -/
noncomputable section
namespace Feit.BKNTOriginalComplexReturnR51
open BKNT BKNTOrdinaryInertiaR51 BKNTOriginalReturnCochainR51

variable {G : Type*} [Group G] [Finite G]
  {N H : Subgroup G} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N}
  {φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)}
  (D : GaloisDominance N H θ φ)

include D in
theorem original_common_complex_return (σ : Galois)
    (hσ : FixesFieldInCyclotomicClosure φ.field σ) :
    ∃ v : Quotient (N := N) (θ := θ) → cyclotomicClosureˣ,
    ∃ T : (Matrix (Fin D.upper.degree) (Fin D.upper.degree) ℂ)ˣ,
    ∃ U : (Matrix (Fin D.lower.degree) (Fin D.lower.degree) ℂ)ˣ,
      v 1 = 1 ∧
      (∀ g : inertia N θ,
        (T : Matrix _ _ ℂ) * D.upper.twistedMatrix 1 g.val σ =
          ((v (QuotientGroup.mk' BKNTQuotientFactorR51.normal g) : cyclotomicClosure) : ℂ) •
            D.upper.complexMatrix g.val * (T : Matrix _ _ ℂ)) ∧
      (∀ k : BKNTRestrictedGeometryR51.lower N H θ,
        (U : Matrix _ _ ℂ) * D.lower.twistedMatrix 1 ⟨k.val.val, k.property⟩ σ =
          ((v (QuotientGroup.mk' BKNTQuotientFactorR51.normal k.val) : cyclotomicClosure) : ℂ) •
            D.lower.complexMatrix ⟨k.val.val, k.property⟩ * (U : Matrix _ _ ℂ)) := by
  have hl : JointFix (N.subgroupOf H) φ (1 : H) σ := by
    simpa only [JointFix, map_one, MulAut.one_apply] using
      (φ.fixes_field_iff_fixes_closureCharacter σ).mp hσ
  have hu : JointFix N θ (1 : G) σ := (D.stabilizers 1 σ).mpr hl
  obtain ⟨μ, hμ1, hμ, T, U, hT, hU⟩ := D.common_return 1 σ hu
  obtain ⟨v, hv1, hv⟩ := original_same_cyclotomic_cochain D.upper σ μ hμ1 hμ T hT
  refine ⟨v, T, U, hv1, ?_, ?_⟩
  · intro g
    have he := congrArg Units.val (hv g)
    change (((v (QuotientGroup.mk' BKNTQuotientFactorR51.normal g)) :
      cyclotomicClosure) : ℂ) = (μ g.val : ℂ) at he
    rw [he]
    exact hT g.val ((mem_inertia_iff N θ g.val).mp g.property)
  · intro k
    have hk : Inertia (N.subgroupOf H) φ (⟨k.val.val, k.property⟩ : H) :=
      (D.stabilizers ⟨k.val.val, k.property⟩ 1).mp
        ((mem_inertia_iff N θ k.val.val).mp k.val.property)
    have he := congrArg Units.val (hv k.val)
    change (((v (QuotientGroup.mk' BKNTQuotientFactorR51.normal k.val)) :
      cyclotomicClosure) : ℂ) = (μ k.val.val : ℂ) at he
    rw [he]
    exact hU ⟨k.val.val, k.property⟩ hk

end Feit.BKNTOriginalComplexReturnR51

run_cmd do
  match ← Lean.getConstInfo ``Feit.BKNTOriginalComplexReturnR51.original_common_complex_return with
  | .thmInfo _ => Lean.logInfo "FEIT_EXPORT Feit.BKNTOriginalComplexReturnR51.original_common_complex_return"
  | _ => throwError "Not a theorem"
