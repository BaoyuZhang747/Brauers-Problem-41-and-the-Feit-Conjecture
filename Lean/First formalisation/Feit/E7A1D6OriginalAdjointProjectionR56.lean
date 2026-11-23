import Feit.E8RealOddOriginalFixedQuotientR50

/-! The original D4 adjoint quotient with its nontrivial target Frobenius.
Restrict the SAME geometric quotient to the preimage of target fixed points,
then reuse the retained kernel-Lang correction theorem. No surjectivity of
the rational-point quotient is assumed. Connected-centre Lang applicability
and the geometric quotient map remain precise original source inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalAdjointProjectionR56
open E8RealOddOriginalFixedQuotientR50 (fixed)

variable {Lbar Hbar : Type*} [Group Lbar] [Group Hbar]
  (q : Lbar →* Hbar) (F : Lbar →* Lbar) (FH : Hbar →* Hbar)
  (hcov : ∀ x, q (F x) = FH (q x))

/-- The literal quotient on the original fixed-point groups. -/
def fixedProjection : fixed F →* fixed FH :=
  (q.comp (fixed F).subtype).codRestrict (fixed FH) (fun x => by
    change FH (q x.val) = q x.val
    rw [← hcov, show F x.val = x.val from x.property])

/-- Apply the retained correction theorem on q-preimage(Fix FH), where its
trivial-target-action hypothesis is actually valid. -/
theorem fixedProjection_surjective (hq : Function.Surjective q)
    (hLang : ∀ t : Lbar, t ∈ q.ker → ∃ b : Lbar, b ∈ q.ker ∧ b⁻¹ * F b = t) :
    Function.Surjective (fixedProjection q F FH hcov) := by
  let N : Subgroup Lbar := (fixed FH).comap q
  let Q : N →* fixed FH := (q.comp N.subtype).codRestrict (fixed FH) (fun x => x.property)
  let FN : N →* N := (F.comp N.subtype).codRestrict N (fun x => by
    change FH (q (F x.val)) = q (F x.val)
    rw [hcov, show FH (q x.val) = q x.val from x.property]
    exact x.property)
  have hQ : Function.Surjective Q := by
    intro a
    obtain ⟨x, hx⟩ := hq a.val
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change FH (q x) = q x
    rw [hx]
    exact a.property
  have hFQ (x : N) : Q (FN x) = Q x := by
    apply Subtype.ext
    exact (hcov x.val).trans x.property
  have hLangN (t : N) (ht : t ∈ Q.ker) :
      ∃ b : N, b ∈ Q.ker ∧ b⁻¹ * FN b = t := by
    have htq : t.val ∈ q.ker := congrArg Subtype.val ht
    obtain ⟨b, hb, he⟩ := hLang t.val htq
    have hbN : b ∈ N := by
      change FH (q b) = q b
      rw [show q b = 1 from hb, map_one]
    refine ⟨⟨b, hbN⟩, Subtype.ext hb, Subtype.ext he⟩
  intro a
  obtain ⟨x, hx⟩ :=
    E8RealOddOriginalFixedQuotientR50.original_fixed_projection_surjective
      Q FN Q.ker rfl hQ hFQ hLangN a
  refine ⟨⟨x.val.val, congrArg Subtype.val x.property⟩, ?_⟩
  exact hx

variable {L H : Type*} [Group L] [Group H]
  (eL : L ≃* fixed F) (eH : fixed FH ≃* H)

/-- Transport that same fixed quotient to the original finite Levi/model. -/
def originalProjection : L →* H :=
  eH.toMonoidHom.comp ((fixedProjection q F FH hcov).comp eL.toMonoidHom)

theorem originalProjection_surjective (hq : Function.Surjective q)
    (hLang : ∀ t : Lbar, t ∈ q.ker → ∃ b : Lbar, b ∈ q.ker ∧ b⁻¹ * F b = t) :
    Function.Surjective (originalProjection q F FH hcov eL eH) :=
  eH.surjective.comp ((fixedProjection_surjective q F FH hcov hq hLang).comp eL.surjective)

end Feit.E7A1D6OriginalAdjointProjectionR56
