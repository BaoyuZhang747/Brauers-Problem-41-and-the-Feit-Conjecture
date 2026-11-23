import Feit.MarkedUnitaryQuotientProvenanceR6
import Feit.OrdinaryLiftFixedConstituentR6

/-! A fixed original SU constituent gives a norm-one determinant twist.
The same raw coefficient automorphism acts on ambient GU and the paired
Levi after the proved inner/correction removal. -/

noncomputable section
namespace Feit.MarkedUnitaryFixedLiftActionR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryTrackedLiftR6 MarkedUnitaryStandardProjectionR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v p : ℕ) [Fact p.Prime] [CharP F p]

local instance : Finite (standardGU F K hquad (2*l+v)) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (2*l+v)) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hl : 0<l) (b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v))
  (E : ambientActions F K hquad l v)
  (hE : ∀ x, E.val (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x))
  (EP : MulAut (standardParabolic F K hquad l v)) (hEP : ∀ t, (EP t).val=E.val t.val)
  (EL : MulAut (unitaryLevi F K hquad l v))
  (hsquare : ∀ t, standardProjection F K hquad l v (EP t)=EL (standardProjection F K hquad l v t))

include p hl hE hEP hsquare in
theorem same_standard_twist (rho : Irr (standardGU F K hquad (2*l+v)))
    (psi : Irr (unitaryLevi F K hquad l v)) (chi : Irr (standardSU F K hquad (2*l+v)))
    (hchi : Irr.LiesAbove (toGU F K hquad (2*l+v)) chi rho)
    (hfixed : Irr.automorphism b.val chi=chi) :
    ∃ τ : K ≃+* K, ∃ ell : normOneUnits F K hquad →* ℂˣ,
      Irr.automorphism E.val rho=rho.twist (ell.comp (determinantHom F K hquad (2*l+v))) ∧
      Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ) rho=
        rho.twist (ell.comp (determinantHom F K hquad (2*l+v))) ∧
      Irr.automorphism EL psi=Irr.automorphism (coefficientLevi F K hquad l v τ) psi := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨ell,he,_⟩ := OrdinaryLiftFixedConstituentR6.lift_fixed_constituent
    (determinantHom F K hquad (2*l+v)) (toGU F K hquad (2*l+v))
    (inclusion_injective F K hquad l v) (determinantHom_ker F K hquad (2*l+v))
    (determinantHom_surjective F K hquad (2*l+v) (by omega))
    rho chi hchi b.val E.val hE hfixed
  obtain ⟨τ,hR,hL⟩ := MarkedUnitaryQuotientProvenanceR6.simultaneous_character_normal_form
    F K hquad l v p hl b E hE EP hEP EL hsquare rho psi
  exact ⟨τ,ell,he,hR.symm.trans he,hL⟩

end Feit.MarkedUnitaryFixedLiftActionR6
