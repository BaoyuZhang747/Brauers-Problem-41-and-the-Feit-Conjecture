import Feit.MarkedLinearRetainedLiftR6
import Feit.MarkedLinearStandardActionsR6
import Feit.TrackedParabolicLiftR6

/-! The chosen SL factor has an ambient lift in the genuine inner plus
field/graph subgroup. Generator provenance survives the correction. -/

noncomputable section
namespace Feit.MarkedLinearTrackedLiftR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearParabolicSupplementR6
open MarkedUnitaryHyperbolicFormR6 MarkedLinearStandardActionsR6

variable (K : Type) [Field K] [Finite K] (l v : ℕ)

def ambientActions : Subgroup (MulAut (ambient K l v)) :=
  (MulAut.conj : ambient K l v →* MulAut (ambient K l v)).range ⊔ standardActions K l v

theorem inner_mem (g : ambient K l v) : MulAut.conj g ∈ ambientActions K l v :=
  (show (MulAut.conj : ambient K l v →* MulAut (ambient K l v)).range ≤
    ambientActions K l v from le_sup_left) ⟨g,rfl⟩

theorem standard_mem (s : standardActions K l v) : s.val ∈ ambientActions K l v :=
  (show standardActions K l v ≤ ambientActions K l v from le_sup_right) s.property

theorem inverseTranspose_mem :
    (MatrixGraphFrobeniusR3.inverseTranspose : MulAut (ambient K l v)) ∈ ambientActions K l v := by
  have he : MatrixGraphFrobeniusR3.inverseTranspose =
      MulAut.conj ((formUnit K l v)⁻¹)*MarkedLinearGraphAutomorphismR6.graph K l v := by
    apply MulEquiv.ext
    intro g
    change _=(formUnit K l v)⁻¹*MarkedLinearGraphAutomorphismR6.graph K l v g*((formUnit K l v)⁻¹)⁻¹
    rw [MarkedLinearGraphAutomorphismR6.graph_conjugation]
    group
  rw [he]
  exact (ambientActions K l v).mul_mem (inner_mem K l v _)
    (standard_mem K l v ⟨_,graph_mem K l v⟩)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

theorem generator_tracked (a : MulAut (Matrix.SpecialLinearGroup (Index l v) K))
    (ha : a ∈ StandardLinearAutomorphismsR3.generators K (Index l v) p) :
    LiftedPairFactorizationR6.HasLiftPairFactor Matrix.SpecialLinearGroup.toGL
      (conjugation K l v) (BKNT.subgroupAutomorphisms (specialParabolic K l v)) a ∧
    ∃ E : ambientActions K l v, ∀ x,
      E.val (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (a x) := by
  refine ⟨generators_lift_factor K l v p a ha,?_⟩
  rcases ha with ⟨g,rfl⟩ | ⟨τ,rfl⟩ | rfl
  · exact ⟨⟨MulAut.conj g,inner_mem K l v g⟩,
      fun x => (LinearMatrixConjugationR3.toGL_specialLinear g x).symm⟩
  · exact ⟨⟨MatrixGraphFrobeniusR3.coefficients τ.toRingEquiv,
      standard_mem K l v ⟨_,coefficients_mem K l v τ.toRingEquiv⟩⟩,
      fun x => (MarkedSpecialLinearAutomorphismsR6.toGL_coefficients K l v τ.toRingEquiv x).symm⟩
  · exact ⟨⟨MatrixGraphFrobeniusR3.inverseTranspose,inverseTranspose_mem K l v⟩,
      fun x => (StandardLinearAutomorphismsR3.toGL_graph K (Index l v) x).symm⟩

variable [CharP K p]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) K)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient K (Index l v))]

include p hKL in
theorem full_tracked_factor (hl : 0<l) (hn : 3≤Fintype.card (Index l v))
    (a : MulAut (Matrix.SpecialLinearGroup (Index l v) K)) :
    ∃ n : Matrix.SpecialLinearGroup (Index l v) K,
      ∃ b : BKNT.subgroupAutomorphisms (specialParabolic K l v), a=MulAut.conj n*b.val ∧
      ∃ E : ambientActions K l v,
        (∀ x, E.val (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x)) ∧
      ∃ EP : MulAut (parabolic K l v), (∀ t, (EP t).val=E.val t.val) ∧
      ∃ EL : MulAut (levi K l v), ∀ t, leviProjection K l v (EP t)=EL (leviProjection K l v t) := by
  have ha : a ∈ StandardLinearAutomorphismsR3.generated K (Index l v) p := by
    rw [StandardLinearGenerationR3.generated_eq_top hKL p K (Index l v) hn]
    trivial
  have ht := TrackedParabolicLiftR6.tracked_of_generators Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective (conjugation K l v) (conjugation_square K l v)
    (specialParabolic K l v) (ambientActions K l v)
    (StandardLinearAutomorphismsR3.generators K (Index l v) p) (generator_tracked K l v p) a ha
  obtain ⟨n,b,hab,E,hE⟩ := TrackedParabolicLiftR6.inner_subgroup_tracked_factor
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (conjugation K l v) (conjugation_square K l v) (specialParabolic K l v) (ambientActions K l v)
    (parabolic K l v) (exists_specialLinear_parabolic_factor K l v hl)
    (parabolic_conjugation K l v) (inner_mem K l v) a ht
  exact ⟨n,b,hab,E,hE,MarkedLinearRetainedLiftR6.parabolicAutomorphism K l v p hl b E.val hE,
    MarkedLinearRetainedLiftR6.parabolicAutomorphism_val K l v p hl b E.val hE,
    MarkedLinearRetainedLiftR6.leviAutomorphism K l v p hl b E.val hE,
    MarkedLinearRetainedLiftR6.projection_square K l v p hl b E.val hE⟩

end Feit.MarkedLinearTrackedLiftR6
