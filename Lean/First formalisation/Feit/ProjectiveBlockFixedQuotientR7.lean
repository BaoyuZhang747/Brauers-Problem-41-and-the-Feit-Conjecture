import Feit.ProjectiveMatrixFixedFiniteR7

/-! The actual fixed block centralizer surjects onto the fixed projective
block group. Scalar correction preserves the SAME weight centralizer, so
fixed points of its projective image are precisely the image of its actual
fixed points. No fixed-point exactness, Lang or DL premise is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.ProjectiveBlockFixedQuotientR7
open Matrix GeneralLinearWeightCentralizerR6 LangFixedTransporterR3
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3
open ProjectiveMatrixFrobeniusR7 ProjectiveMatrixFixedFiniteR7

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] (w : I → ℤ)

theorem scalar_mem (a : Lˣ) : GeneralLinearGroup.scalar I a∈centralizer I w L := by
  apply (mem_centralizer I w L _).mpr
  intro i j hij
  have hne : i≠j := fun h => hij (congrArg w h)
  change (Matrix.scalar I (a:L)) i j=0
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ hne]

theorem projective_block_iff (g : GeneralLinearGroup I L) :
    ProjGenLinGroup.mk g∈(centralizer I w L).map ProjGenLinGroup.mk ↔ g∈centralizer I w L := by
  constructor
  · rintro ⟨h,hh,hhg⟩
    obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hhg
    rw [←ha]
    exact (centralizer I w L).mul_mem hh (scalar_mem I L w a)
  · intro hg
    exact ⟨g,hg,rfl⟩

theorem projective_block_stable (e : Equiv.Perm I)
    (he : ∀ i j, w (e i) = w (e j) ↔ w i = w j) (b : Bool) (f : L≃+*L)
    (x : ProjGenLinGroup I L) :
    action I L e b f x∈(centralizer I w L).map ProjGenLinGroup.mk ↔
      x∈(centralizer I w L).map ProjGenLinGroup.mk := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [action_mk,projective_block_iff,projective_block_iff]
  exact ambient_mem I L w e he b f g

variable (F : Type*) [Field F] [Finite F] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]

abbrev fixedBlock (e : Equiv.Perm I) (b : Bool) :=
  centralizer I w L ⊓ fixedSubgroup (ambient I L e b (qFrobeniusEquiv F L))

abbrev fixedProjectiveBlock (e : Equiv.Perm I) (b : Bool) :=
  (centralizer I w L).map ProjGenLinGroup.mk ⊓
    fixedSubgroup (action I L e b (qFrobeniusEquiv F L))

theorem exists_fixed_block_lift (e : Equiv.Perm I) (b : Bool) (x : ProjGenLinGroup I L)
    (hx : x∈fixedProjectiveBlock I L w F e b) :
    ∃g : GeneralLinearGroup I L,g∈fixedBlock I L w F e b ∧ ProjGenLinGroup.mk g=x := by
  obtain ⟨g,hg,hxg⟩ := exists_fixed_lift I L F e b x hx.2
  refine ⟨g,⟨?_,hg⟩,hxg⟩
  apply (projective_block_iff I L w g).mp
  rw [hxg]
  exact hx.1

def fixedBlockProjection (e : Equiv.Perm I) (b : Bool) :
    fixedBlock I L w F e b →* fixedProjectiveBlock I L w F e b where
  toFun g := ⟨ProjGenLinGroup.mk g.val,⟨⟨g.val,g.property.1,rfl⟩,by
    change action I L e b (qFrobeniusEquiv F L) (ProjGenLinGroup.mk g.val) =
      ProjGenLinGroup.mk g.val
    rw [action_mk]
    exact congrArg ProjGenLinGroup.mk g.property.2⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem fixedBlockProjection_surjective (e : Equiv.Perm I) (b : Bool) :
    Function.Surjective (fixedBlockProjection I L w F e b) := by
  intro x
  obtain ⟨g,hg,hxg⟩ := exists_fixed_block_lift I L w F e b x.val x.property
  exact ⟨⟨g,hg⟩,Subtype.ext hxg⟩

theorem fixed_block_image (e : Equiv.Perm I) (b : Bool) :
    (fixedBlock I L w F e b).map ProjGenLinGroup.mk=fixedProjectiveBlock I L w F e b := by
  apply le_antisymm
  · rintro x ⟨g,hg,rfl⟩
    exact (fixedBlockProjection I L w F e b ⟨g,hg⟩).property
  · intro x hx
    exact exists_fixed_block_lift I L w F e b x hx

def fixedBlockQuotientEquiv (e : Equiv.Perm I) (b : Bool) :
    (fixedBlock I L w F e b ⧸ (fixedBlockProjection I L w F e b).ker) ≃*
      fixedProjectiveBlock I L w F e b :=
  QuotientGroup.quotientKerEquivOfSurjective _ (fixedBlockProjection_surjective I L w F e b)

end Feit.ProjectiveBlockFixedQuotientR7
