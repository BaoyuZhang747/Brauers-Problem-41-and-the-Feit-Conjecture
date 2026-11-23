import Feit.QuotientCharacterCommonReturnR11
import Feit.CyclicAutomorphismAmbient

/-! Compose the SAME field return through the smaller normal quotient.
Both characters may be nonlinear. No cyclicity of the full quotient is used. -/
noncomputable section
namespace Feit.E7A1D6QuotientReturnR39
open CyclicAutomorphismAmbient (Ambient normal quotientEquiv)

variable {G : Type*} [Group G] [Finite G]

/-- The two fixed-pair returns retain the same line on the required quotient. -/
theorem same_quotient_return (phi : MulAut G)
    (S H : Subgroup (Ambient phi)) [S.Normal] (hSD : S ≤ normal phi)
    (X : Irr (Ambient phi)) (Y : Irr H)
    (hA : BrauerRealisationInput (Ambient phi)) (hH : BrauerRealisationInput H)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (aE : Subgroup.zpowers phi →* ℂˣ)
    (hX : Irr.galoisConjugate hA sigma X =
      X.twist (aE.comp SemidirectProduct.rightHom))
    (hY : Irr.galoisConjugate hH sigma Y =
      Y.twist (aE.comp (SemidirectProduct.rightHom.comp H.subtype))) :
    ∃ aS : Ambient phi ⧸ S →* ℂˣ,
      (∀ q, aS q = aE (quotientEquiv phi
        (QuotientGroup.map S (normal phi) (MonoidHom.id (Ambient phi)) hSD q))) ∧
      Irr.galoisConjugate hA sigma X = X.twist (aS.comp (QuotientGroup.mk' S)) ∧
      Irr.galoisConjugate hH sigma Y =
        Y.twist (aS.comp ((QuotientGroup.mk' S).comp H.subtype)) := by
  let aD : Ambient phi ⧸ normal phi →* ℂˣ := aE.comp (quotientEquiv phi).toMonoidHom
  let qSD : Ambient phi ⧸ S →* Ambient phi ⧸ normal phi :=
    QuotientGroup.map S (normal phi) (MonoidHom.id (Ambient phi)) hSD
  let aS : Ambient phi ⧸ S →* ℂˣ := aD.comp qSD
  have hcomp : aS.comp (QuotientGroup.mk' S) = aE.comp SemidirectProduct.rightHom := by
    ext g
    rfl
  have hcompH : aS.comp ((QuotientGroup.mk' S).comp H.subtype) =
      aE.comp (SemidirectProduct.rightHom.comp H.subtype) := by
    ext g
    rfl
  refine ⟨aS, (fun _ => rfl), ?_, ?_⟩
  · rw [hcomp]
    exact hX
  · rw [hcompH]
    exact hY

end Feit.E7A1D6QuotientReturnR39
