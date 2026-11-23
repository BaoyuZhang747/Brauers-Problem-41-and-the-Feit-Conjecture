import Feit.StandardUnitaryStabilizerImageR7
import Feit.SourceUnitaryPublishedActionRepresentativesR7

/-! An actual group of paired GU/SU automorphisms preserving the SAME
rational full-orbit subgroups and inducing EXACTLY the original full
character-stabilizer image E. It is constructed by intersecting the proved
corrected-word subgroup with the inverse image of E; surjectivity onto E is
derived from full SU classification and original-character scalar returns.
No chosen outer section or corrected character fixedness is asserted. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryWholeImageLiftsR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3 SourceUnitaryActionOuterR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open NormalizedUnitarySourceCharacterInterfaceR6

section Projection
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def outerHom : SourceUnitaryCorrectedWordsR7.Pair F n K hquad →* Outer F K hquad n :=
  (projection F K hquad n).comp (MonoidHom.snd _ _)
end Projection

section Words
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (chi : Irr (standardSU F K hquad n))

def imageWords : Subgroup (SourceUnitaryCorrectedWordsR7.Pair F n K hquad) :=
  SourceUnitaryCorrectedWordsR7.words F L d n lam hn hLang K hquad e ⊓
    (StandardUnitaryStabilizerImageR7.image F K hquad n chi).comap (outerHom F K hquad n)

theorem imageWords_mem_L (a : imageWords F L d n lam hn hLang K hquad e chi)
    (g : standardGU F K hquad n) :
    a.val.1 g∈SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L d n lam hn hLang K hquad e ↔
      g∈SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L d n lam hn hLang K hquad e :=
  SourceUnitaryCorrectedWordsR7.word_mem_L F L d n lam hn hLang K hquad e ⟨a.val,a.property.1⟩ g

theorem imageWords_mem_M (a : imageWords F L d n lam hn hLang K hquad e chi)
    (g : standardSU F K hquad n) :
    a.val.2 g∈SourceUnitaryRationalOrbitSubgroupR6.subgroupM F L d n lam hn hLang K hquad e ↔
      g∈SourceUnitaryRationalOrbitSubgroupR6.subgroupM F L d n lam hn hLang K hquad e :=
  SourceUnitaryCorrectedWordsR7.word_mem_M F L d n lam hn hLang K hquad e ⟨a.val,a.property.1⟩ g

theorem imageWords_toGU (a : imageWords F L d n lam hn hLang K hquad e chi)
    (g : standardSU F K hquad n) :
    toGU F K hquad n (a.val.2 g)=a.val.1 (toGU F K hquad n g) :=
  SourceUnitaryCorrectedWordsR7.word_toGU F L d n lam hn hLang K hquad e ⟨a.val,a.property.1⟩ g
end Words

section Source
local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)


variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n)


include hE2 hrho hchi hsep hGU hKL hn3 in
theorem representative (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
    (x : StandardUnitaryStabilizerImageR7.image F K hquad n chi) :
    ∃a : imageWords F L (commonLevel n) n alpha hn hLang K hquad e chi,
      projection F K hquad n a.val.2=x.val := by
  obtain ⟨g,tau,hfix,hproj⟩ := StandardUnitaryStabilizerImageR7.image_representative
    F K hquad n hKL hn3 chi x
  obtain ⟨a,t,hGUa,hSUa,hqa⟩ := SourceUnitaryPublishedActionRepresentativesR7.coefficient_representative
    h hb hJordan hGU hsep F K L hquad e hGrove hLang p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  have hax : projection F K hquad n a.val.2=x.val := by
    rw [map_mul,conjugation_projection,one_mul] at hqa
    exact hqa.trans hproj
  refine ⟨⟨a.val,⟨a.property,?_⟩⟩,hax⟩
  change projection F K hquad n a.val.2∈StandardUnitaryStabilizerImageR7.image F K hquad n chi
  rw [hax]
  exact x.property

include hE2 hrho hchi hsep hGU hKL hn3 in
theorem imageWords_map (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L) :
    (imageWords F L (commonLevel n) n alpha hn hLang K hquad e chi).map (outerHom F K hquad n)=
      StandardUnitaryStabilizerImageR7.image F K hquad n chi := by
  apply le_antisymm
  · rintro x ⟨a,ha,rfl⟩
    exact ha.2
  · intro x hx
    obtain ⟨a,ha⟩ := representative h hb hJordan hGU hsep F K L hquad e hGrove
      p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 hLang ⟨x,hx⟩
    exact ⟨a.val,a.property,ha⟩

end Source
end Feit.SourceUnitaryWholeImageLiftsR7
