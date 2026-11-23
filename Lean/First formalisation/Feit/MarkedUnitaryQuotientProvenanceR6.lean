import Feit.MarkedUnitaryTrackedLiftR6
import Feit.MarkedUnitaryStandardProjectionR6
import Feit.ConjugationStandardFactorR6
import Feit.ProjectedInnerStandardActionR6

/-! The tracked ambient GU factor induces an inner Levi action times one
literal coefficient automorphism. The exact standard/hyperbolic square is
proved, so no arbitrary quotient-character covariance is inferred. -/

noncomputable section
namespace Feit.MarkedUnitaryQuotientProvenanceR6
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryStandardActionsR6
open MarkedUnitaryStandardAutomorphismsR6 MarkedUnitarySpecialAutomorphismsR6
open MarkedUnitarySpecialNormalizerR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryTrackedLiftR6
open MarkedUnitaryStandardProjectionR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v p : ℕ) [Fact p.Prime] [CharP F p]

local instance : Finite (standardSU F K hquad (2*l+v)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hl : 0<l) (b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v))
  (E : ambientActions F K hquad l v)
  (hE : ∀ x, E.val (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x))
  (EP : MulAut (standardParabolic F K hquad l v)) (hEP : ∀ t, (EP t).val=E.val t.val)
  (EL : MulAut (unitaryLevi F K hquad l v))
  (hsquare : ∀ t, standardProjection F K hquad l v (EP t)=EL (standardProjection F K hquad l v t))

include p hl hE hEP hsquare in
theorem quotient_normal_form :
    ∃ g : standardParabolic F K hquad l v, ∃ τ : K ≃+* K,
      E.val=MulAut.conj g.val*standardAutomorphism F K hquad l v τ ∧
      EL=MulAut.conj (standardProjection F K hquad l v g)*coefficientLevi F K hquad l v τ := by
  let Q := (standardSpecialParabolic F K hquad l v).map (toGU F K hquad (2*l+v))
  have hS : ∀ s : standardActions F K hquad l v, ∀ x, s.val x∈Q ↔ x∈Q := by
    intro s x
    obtain ⟨τ,hs⟩ := s.property
    rw [hs]
    let bτ : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v) :=
      ⟨standardSpecialAutomorphism F K hquad l v τ,standardSpecialParabolic_mem_iff F K hquad l v τ⟩
    exact RetainedParabolicLiftR6.image_mem_iff (toGU F K hquad (2*l+v))
      (standardSpecialParabolic F K hquad l v) bτ (standardAutomorphism F K hquad l v τ)
      (standard_toGU F K hquad l v τ) x
  obtain ⟨g,s,he⟩ := ConjugationStandardFactorR6.parabolic_factor (standardActions F K hquad l v)
    Q (standardParabolic F K hquad l v)
    (MarkedUnitaryStandardNormalizerR6.standardSpecialImage_normalizer F K hquad l v p hl)
    hS E.val E.property
    (RetainedParabolicLiftR6.image_mem_iff (toGU F K hquad (2*l+v))
      (standardSpecialParabolic F K hquad l v) b E.val hE)
  obtain ⟨τ,hs⟩ := s.property
  rw [hs] at he
  have hp : EP=MulAut.conj g*coefficientParabolic F K hquad l v τ := by
    apply MulEquiv.ext
    intro t
    apply Subtype.ext
    rw [hEP]
    change E.val t.val=g.val*(coefficientParabolic F K hquad l v τ t).val*g.val⁻¹
    rw [coefficientParabolic_val,he]
    rfl
  refine ⟨g,τ,he,?_⟩
  exact ProjectedInnerStandardActionR6.quotient_factor (standardProjection F K hquad l v)
    (standardProjection_surjective F K hquad l v) EP (coefficientParabolic F K hquad l v τ)
    EL (coefficientLevi F K hquad l v τ) hsquare
    (MarkedUnitaryStandardProjectionR6.projection_square F K hquad l v τ) g hp

include p hl hE hEP hsquare in
theorem character_normal_form (psi : Irr (unitaryLevi F K hquad l v)) :
    ∃ τ : K ≃+* K,
      Irr.automorphism EL psi=Irr.automorphism (coefficientLevi F K hquad l v τ) psi := by
  obtain ⟨g,τ,_,he⟩ := quotient_normal_form F K hquad l v p hl b E hE EP hEP EL hsquare
  refine ⟨τ,?_⟩
  rw [he,Irr.automorphism_mul]
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro x
  exact (Irr.automorphism (coefficientLevi F K hquad l v τ) psi).apply_conj x
    (standardProjection F K hquad l v g)

theorem standard_character_action (τ : K ≃+* K) (rho : Irr (standardGU F K hquad (2*l+v))) :
    Irr.automorphism (standardAutomorphism F K hquad l v τ) rho=
      Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ) rho := by
  rw [standardAutomorphism_semilinear]
  change Irr.automorphism (MulAut.conj (correctionInGU F K hquad l v τ)*
    StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ) rho=_
  rw [Irr.automorphism_mul]
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro x
  exact (Irr.automorphism
    (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ) rho).apply_conj
      x (correctionInGU F K hquad l v τ)

include p hl hE hEP hsquare in
theorem simultaneous_character_normal_form (rho : Irr (standardGU F K hquad (2*l+v)))
    (psi : Irr (unitaryLevi F K hquad l v)) :
    ∃ τ : K ≃+* K,
      Irr.automorphism E.val rho=Irr.automorphism
        (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ) rho ∧
      Irr.automorphism EL psi=Irr.automorphism (coefficientLevi F K hquad l v τ) psi := by
  obtain ⟨g,τ,he,hL⟩ := quotient_normal_form F K hquad l v p hl b E hE EP hEP EL hsquare
  refine ⟨τ,?_,?_⟩
  · rw [← standard_character_action F K hquad l v τ rho,he,Irr.automorphism_mul]
    apply (Irr.automorphism_eq_self_iff _ _).mpr
    intro x
    exact (Irr.automorphism (standardAutomorphism F K hquad l v τ) rho).apply_conj x g.val
  · rw [hL,Irr.automorphism_mul]
    apply (Irr.automorphism_eq_self_iff _ _).mpr
    intro x
    exact (Irr.automorphism (coefficientLevi F K hquad l v τ) psi).apply_conj x
      (standardProjection F K hquad l v g)

end Feit.MarkedUnitaryQuotientProvenanceR6
