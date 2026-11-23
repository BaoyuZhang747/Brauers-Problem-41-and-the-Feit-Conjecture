import Feit.OrdinaryUnitarySemilinearPairR6
import Feit.LiftedPairFactorizationR6
import Feit.OrdinaryKernelSelectedPairInertiaR6
import Feit.StandardUnitaryFullPairSupplementR3

/-! Literal GU and coefficient generators lift to ambient GU and factor
through the original signed U1/eta pair. Actual commuting squares propagate
these facts to the generated subgroup. The separately reviewed projective
automorphism-generation input gives all automorphisms only under its exact
perfectness, simple whole-center quotient and rank hypotheses. The factor
here is GU, not SU; no selected-character or inner supplement is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnitaryGeneratedPairR6
open OrdinaryUnitarySemilinearPairR6 OrdinaryUnitaryDatumPairR6
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryAmbientDeterminantR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

local instance : Finite (unitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

abbrev conjugationHom : unitarySubgroup F K hquad lengths →*
    MulAut (specialUnitarySubgroup F K hquad lengths) :=
  OrdinaryKernelSelectedPairInertiaR6.conjugationHom (ambientDet F K hquad lengths)
    (specialUnitaryInclusion F K hquad lengths) (inclusion_injective F K hquad lengths)
    (determinant_ker F K hquad lengths)

theorem conjugation_original (g : unitarySubgroup F K hquad lengths)
    (u : specialUnitarySubgroup F K hquad lengths) :
    specialUnitaryInclusion F K hquad lengths (conjugationHom F K hquad lengths g u) =
      g * specialUnitaryInclusion F K hquad lengths u * g⁻¹ :=
  OrdinaryKernelSelectedPairInertiaR6.conjugation_original _ _ _ _ g u

def semilinearLift (B : standardGU F K hquad (∑ s, lengths s)) (tau : K ≃+* K) :
    MulAut (unitarySubgroup F K hquad lengths) :=
  MulAut.congr (standardUnitaryEquiv F K hquad lengths).symm
    ((StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad _ tau).trans
      (MulAut.conj B))

theorem semilinearLift_square
    (B : standardGU F K hquad (∑ s, lengths s)) (tau : K ≃+* K)
    (u : specialUnitarySubgroup F K hquad lengths) :
    semilinearLift F K hquad lengths B tau (specialUnitaryInclusion F K hquad lengths u) =
      specialUnitaryInclusion F K hquad lengths
        (toRaw F K hquad lengths
          (StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad _ B tau) u) := by
  apply (standardUnitaryEquiv F K hquad lengths).injective
  change (standardUnitaryEquiv F K hquad lengths)
      ((standardUnitaryEquiv F K hquad lengths).symm _) =
    toGU F K hquad _ (standardSpecialUnitaryEquiv F K hquad lengths
      (toRaw F K hquad lengths
        (StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad _ B tau) u))
  rw [MulEquiv.apply_symm_apply, toRaw_apply]
  rfl

def generated : Subgroup (MulAut (specialUnitarySubgroup F K hquad lengths)) :=
  (StandardSpecialUnitaryAutomorphismsR3.generated F K hquad (∑ s, lengths s)).map
    (toRaw F K hquad lengths).toMonoidHom

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

abbrev pair : Subgroup (MulAut (specialUnitarySubgroup F K hquad lengths)) :=
  EmbeddedPairAutomorphismsR3.pairStabilizer
    (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p)

theorem semilinear_hasLiftPairFactor
    (B : standardGU F K hquad (∑ s, lengths s)) (tau : K ≃+* K) :
    LiftedPairFactorizationR6.HasLiftPairFactor
      (specialUnitaryInclusion F K hquad lengths) (conjugationHom F K hquad lengths)
      (pair F K hquad lengths p)
      (toRaw F K hquad lengths
        (StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad _ B tau)) :=
  ⟨semilinearLift F K hquad lengths B tau, semilinearLift_square F K hquad lengths B tau,
    exists_semilinear_pair_factor F K hquad lengths p B tau⟩

theorem generators_hasLiftPairFactor
    (alpha : MulAut (standardSU F K hquad (∑ s, lengths s)))
    (halpha : alpha ∈ StandardSpecialUnitaryAutomorphismsR3.generators F K hquad _) :
    LiftedPairFactorizationR6.HasLiftPairFactor
      (specialUnitaryInclusion F K hquad lengths) (conjugationHom F K hquad lengths)
      (pair F K hquad lengths p) (toRaw F K hquad lengths alpha) := by
  rcases halpha with ⟨B, rfl⟩ | ⟨tau, rfl⟩
  · have he : StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad _ B (RingEquiv.refl K) =
        StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad _ B := by
      apply MulEquiv.ext
      intro u
      apply Subtype.ext
      rw [StandardSpecialUnitaryAutomorphismsR3.semilinear_val,
        StandardSpecialUnitaryAutomorphismsR3.conjugation_val]
      congr 2
    rw [← he]
    exact semilinear_hasLiftPairFactor F K hquad lengths p B _
  · have he : StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad (∑ s, lengths s) 1 tau =
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (∑ s, lengths s) tau := by
      apply MulEquiv.ext
      intro u
      apply Subtype.ext
      simp only [StandardSpecialUnitaryAutomorphismsR3.semilinear_val,
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism_val,
        Subgroup.coe_one, one_mul, inv_one, mul_one]
    rw [← he]
    exact semilinear_hasLiftPairFactor F K hquad lengths p 1 tau

theorem generated_hasLiftPairFactor
    (alpha : MulAut (specialUnitarySubgroup F K hquad lengths))
    (halpha : alpha ∈ generated F K hquad lengths) :
    LiftedPairFactorizationR6.HasLiftPairFactor
      (specialUnitaryInclusion F K hquad lengths) (conjugationHom F K hquad lengths)
      (pair F K hquad lengths p) alpha := by
  have hle : StandardSpecialUnitaryAutomorphismsR3.generated F K hquad (∑ s, lengths s) ≤
      (LiftedPairFactorizationR6.factorSubgroup (specialUnitaryInclusion F K hquad lengths)
        (inclusion_injective F K hquad lengths) (conjugationHom F K hquad lengths)
        (conjugation_original F K hquad lengths) (pair F K hquad lengths p)).comap
          (toRaw F K hquad lengths).toMonoidHom := by
    rw [StandardSpecialUnitaryAutomorphismsR3.generated, Subgroup.closure_le]
    exact generators_hasLiftPairFactor F K hquad lengths p
  obtain ⟨beta, hbeta, rfl⟩ := halpha
  exact hle hbeta

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (∑ s, lengths s))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient
    F K hquad (∑ s, lengths s))]
  (hn : 3 ≤ ∑ s, lengths s)

include hKL hn in
theorem generated_eq_top : generated F K hquad lengths = ⊤ := by
  apply top_unique
  intro alpha _
  obtain ⟨beta, rfl⟩ := (toRaw F K hquad lengths).surjective alpha
  exact ⟨beta, by rw [StandardUnitaryFullPairSupplementR3.generated_eq_top hKL F K hquad _ hn]
                  trivial, rfl⟩

include hKL hn in
theorem full_hasLiftPairFactor (alpha : MulAut (specialUnitarySubgroup F K hquad lengths)) :
    LiftedPairFactorizationR6.HasLiftPairFactor
      (specialUnitaryInclusion F K hquad lengths) (conjugationHom F K hquad lengths)
      (pair F K hquad lengths p) alpha := by
  apply generated_hasLiftPairFactor F K hquad lengths p alpha
  rw [generated_eq_top F K hquad lengths hKL hn]
  trivial

end Feit.OrdinaryUnitaryGeneratedPairR6
