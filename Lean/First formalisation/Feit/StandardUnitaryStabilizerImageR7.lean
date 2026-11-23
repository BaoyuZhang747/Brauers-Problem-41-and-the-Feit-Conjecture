import Feit.StandardUnitaryOuterFactorsR7
import Feit.SourceUnitaryActionOuterR7
import Feit.SelectorStabilizerGeometryR2

/-! The actual full SU character-stabilizer image in the SAME quotient used
for corrected rational actions. The denominator is proved to be exactly the
actual GU-conjugation range. Every class has an actual compensated coefficient
representative, with the quadratic coefficient map giving the standard graph.
No identification with an abstract cyclic field group is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryStabilizerImageR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryOuterFactorsR7 SourceUnitaryActionOuterR7
open StandardSpecialUnitaryAutomorphismsR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def image (chi : Irr (standardSU F K hquad n)) : Subgroup (Outer F K hquad n) :=
  (SelectorStabilizerGeometryR2.automorphisms chi).map (projection F K hquad n)

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem denominator_eq_range (hn : 3≤n) :
    Subgroup.normalClosure (innerDiagonal F K hquad n)=(conjugationHom F K hquad n).range := by
  letI : (conjugationHom F K hquad n).range.Normal := conjugation_range_normal F K hquad n hKL hn
  have hs : ((conjugationHom F K hquad n).range : Set (MulAut (standardSU F K hquad n)))=
      innerDiagonal F K hquad n := by
    rw [MonoidHom.coe_range]
    rfl
  rw [←hs]
  exact Subgroup.normalClosure_eq_self _

include hKL in
theorem projection_kernel (hn : 3≤n) :
    (projection F K hquad n).ker=(conjugationHom F K hquad n).range := by
  rw [projection,QuotientGroup.ker_mk',denominator_eq_range F K hquad n hKL hn]

include hKL in
theorem image_mem_iff_compensated (hn : 3≤n)
    (chi : Irr (standardSU F K hquad n)) (b : MulAut (standardSU F K hquad n)) :
    projection F K hquad n b∈image F K hquad n chi ↔
      ∃g : standardGU F K hquad n,Irr.automorphism (conjugation F K hquad n g*b) chi=chi := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hd : a/b∈Subgroup.normalClosure (innerDiagonal F K hquad n) :=
      QuotientGroup.eq_iff_div_mem.mp he
    rw [denominator_eq_range F K hquad n hKL hn] at hd
    obtain ⟨g,hg⟩ := hd
    have hab : a=conjugation F K hquad n g*b := by
      change conjugation F K hquad n g=a/b at hg
      rw [hg,div_mul_cancel]
    refine ⟨g,?_⟩
    rw [←hab]
    exact ha
  · rintro ⟨g,hg⟩
    refine ⟨conjugation F K hquad n g*b,hg,?_⟩
    rw [map_mul,conjugation_projection,one_mul]

include hKL in
theorem pure_graph_mem_iff (hn : 3≤n) (chi : Irr (standardSU F K hquad n)) :
    projection F K hquad n (graph F K hquad n)∈image F K hquad n chi ↔
      ∃g : standardGU F K hquad n,
        Irr.automorphism (conjugation F K hquad n g*graph F K hquad n) chi=chi :=
  image_mem_iff_compensated F K hquad n hKL hn chi _

include hKL in
theorem image_representative (hn : 3≤n)
    (chi : Irr (standardSU F K hquad n)) (x : image F K hquad n chi) :
    ∃g : standardGU F K hquad n,∃tau : K≃+*K,
      Irr.automorphism (conjugation F K hquad n g*coefficientAutomorphism F K hquad n tau) chi=chi ∧
      projection F K hquad n (coefficientAutomorphism F K hquad n tau)=x.val := by
  obtain ⟨a,ha,he⟩ := x.property
  obtain ⟨g,tau,hb⟩ := full_normal_form F K hquad n hKL hn a
  refine ⟨g,tau,?_,?_⟩
  · rw [←hb]
    exact ha
  · simpa only [hb,map_mul,conjugation_projection,one_mul] using he

end Feit.StandardUnitaryStabilizerImageR7
