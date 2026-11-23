import Feit.EvenDOriginalOrdinaryPreimageR48
import Feit.TrialityOriginalSkewSourceR50

/-! Same normal-product comparison for the corrected even-D actor.
The constant skew-product RawSource geometry is not identified with the
varying-radical geometry. The retained varying skew-word construction gives
an equivariant comparison with the ordinary variety. Published radical
independence is used only on the same normal product and rational series.
The selected signed contraction is then constructed, rather than supplied.
No triality primary subgroup, radical count or full-actor equivariance is
imported. Actual radical, point, root and scheme squares remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalNormalOperatorsR50
open ClassicalCompactSupportInterfaceR8

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (Actor : Subgroup (A ⧸ N))
  (D : EvenDOriginalOrdinaryPreimageR48.RawSource N H Actor)
  (V : TrialityOriginalSkewSourceR50.SkewData D.k N (N.subgroupOf H))

/-- The comparison context is the actual retained varying skew-word
producer; it is not an arbitrary chosen isomorphism outcome. -/
def varyingComparison : CompactSupportEquivariantContextR9.Input D.k
    (N × N.subgroupOf H) :=
  TrialityOriginalSkewSourceR50.comparisonData V

theorem original_normal_operator
    (hSupport : SupportInput D.C) (hIso : IsomorphismTransportInput D.C)
    (series : Set (Irr (N.subgroupOf H)))
    (ordinary : Irr (N.subgroupOf H) → N → ℂ)
    (hOrdinary : ∀ beta ∈ series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace D.C (varyingComparison N H Actor D V).target D.ell
          (varyingComparison N H Actor D V).targetAction) (beta : _ → ℂ)=ordinary beta)
    (hRadical : ∀ beta ∈ series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract D.normalTrace (beta : _ → ℂ)=
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace D.C (varyingComparison N H Actor D V).source D.ell
            (varyingComparison N H Actor D V).sourceAction) (beta : _ → ℂ) n)
    (beta : Irr (N.subgroupOf H)) (hbeta : beta ∈ series) :
    ∃ shift : ℕ, FiniteBimoduleContractionR8.contract D.normalTrace (beta : _ → ℂ)=
      fun n => (-1 : ℂ)^shift * ordinary beta n := by
  have hcomparison :
      eulerTrace D.C (varyingComparison N H Actor D V).source D.ell
        (varyingComparison N H Actor D V).sourceAction =
      eulerTrace D.C (varyingComparison N H Actor D V).target D.ell
        (varyingComparison N H Actor D V).targetAction := by
    funext x
    exact CompactSupportEquivariantContextR9.comparison D.hp D.C hSupport hIso D.ell
      (varyingComparison N H Actor D V) x
  obtain ⟨shift,hshift⟩ := hRadical beta hbeta
  rw [hcomparison,hOrdinary beta hbeta] at hshift
  exact ⟨shift,hshift⟩

/-- The SAME selected normal characters feed the existing Source constructor.
The series, ordinary operator and two geometries stay fixed before selection. -/
theorem source_of_original_normal_operators
    (hSupport : SupportInput D.C) (hIso : IsomorphismTransportInput D.C)
    (series : Set (Irr (N.subgroupOf H)))
    (ordinary : Irr (N.subgroupOf H) → N → ℂ)
    (hOrdinary : ∀ beta ∈ series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace D.C (varyingComparison N H Actor D V).target D.ell
          (varyingComparison N H Actor D V).targetAction) (beta : _ → ℂ)=ordinary beta)
    (hRadical : ∀ beta ∈ series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract D.normalTrace (beta : _ → ℂ)=
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace D.C (varyingComparison N H Actor D V).source D.ell
            (varyingComparison N H Actor D V).sourceAction) (beta : _ → ℂ) n)
    (chi : Irr N) (theta : Irr (N.subgroupOf H)) (htheta : theta ∈ series)
    (sign : ℕ) (hselected : ordinary theta=fun n => (-1 : ℂ)^sign*chi n) :
    Nonempty (EvenDOriginalPreimageSourceR48.Source N H Actor chi theta) := by
  obtain ⟨shift,hshift⟩ := original_normal_operator N H Actor D V hSupport hIso
    series ordinary hOrdinary hRadical theta htheta
  have hcontract : FiniteBimoduleContractionR8.contract D.normalTrace (theta : _ → ℂ)=
      fun n => (-1 : ℂ)^(shift+sign)*chi n := by
    rw [hshift,hselected]
    funext n
    simp only [pow_add,mul_assoc]
  exact ⟨D.sourceOfContraction chi theta (shift+sign) hcontract⟩

set_option pp.maxSteps 20000 in
#check varyingComparison
set_option pp.maxSteps 20000 in
#check original_normal_operator
set_option pp.maxSteps 20000 in
#check source_of_original_normal_operators
end Feit.EvenDOriginalNormalOperatorsR50
