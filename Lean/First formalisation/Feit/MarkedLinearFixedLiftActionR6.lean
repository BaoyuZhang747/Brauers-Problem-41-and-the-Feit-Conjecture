import Feit.MarkedLinearQuotientProvenanceR6
import Feit.OrdinaryLiftFixedConstituentR6

/-! A fixed original SL constituent forces an actual determinant twist.
The same field/graph action is retained for the ambient character and the
induced Levi character; canonical label covariance is a separate next step. -/

noncomputable section
namespace Feit.MarkedLinearFixedLiftActionR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearStandardActionsR6
open MarkedLinearStandardActionProjectionR6 MarkedLinearTrackedLiftR6

variable (K : Type) [Field K] [Finite K] (l v p : ℕ) [Fact p.Prime] [CharP K p]
  (hl : 0<l) (b : BKNT.subgroupAutomorphisms (specialParabolic K l v))
  (E : ambientActions K l v)
  (hE : ∀ x, E.val (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x))
  (EP : MulAut (parabolic K l v)) (hEP : ∀ t, (EP t).val=E.val t.val)
  (EL : MulAut (levi K l v))
  (hsquare : ∀ t, leviProjection K l v (EP t)=EL (leviProjection K l v t))

include p hl hE hEP hsquare in
theorem same_standard_twist (rho : Irr (ambient K l v)) (psi : Irr (levi K l v))
    (chi : Irr (Matrix.SpecialLinearGroup (Index l v) K))
    (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (hfixed : Irr.automorphism b.val chi=chi) :
    ∃ s : standardActions K l v, ∃ ell : Kˣ →* ℂˣ,
      Irr.automorphism E.val rho=rho.twist (ell.comp Matrix.GeneralLinearGroup.det) ∧
      Irr.automorphism s.val rho=rho.twist (ell.comp Matrix.GeneralLinearGroup.det) ∧
      Irr.automorphism EL psi=Irr.automorphism (leviAction K l v s) psi := by
  have hd : Function.Surjective (Matrix.GeneralLinearGroup.det : ambient K l v →* Kˣ) :=
    fun z => ⟨outsideUnit K l v hl z,outsideUnit_det K l v hl z⟩
  obtain ⟨ell,he,_⟩ := OrdinaryLiftFixedConstituentR6.lift_fixed_constituent
    Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) hd
    rho chi hchi b.val E.val hE hfixed
  obtain ⟨s,hR,hL⟩ := MarkedLinearQuotientProvenanceR6.simultaneous_character_normal_form
    K l v p hl b E hE EP hEP EL hsquare rho psi
  exact ⟨s,ell,he,hR.symm.trans he,hL⟩

end Feit.MarkedLinearFixedLiftActionR6
