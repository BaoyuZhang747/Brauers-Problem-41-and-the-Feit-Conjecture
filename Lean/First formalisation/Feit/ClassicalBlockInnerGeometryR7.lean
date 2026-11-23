import Feit.ClassicalBlockDLEquivarianceInterfaceR7
import Feit.BlockReversalMatrixTransportR7
import Feit.InductionEquivariance

/-! Input-free matrix and subgroup facts for actual relative inner actions.
Projective fixedness gives commutation of the full GL conjugation action:
the scalar discrepancy cancels. No DL or relative-Weyl theorem is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalBlockInnerGeometryR7
open Matrix GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7

section Group
variable {G H : Type*} [Group G] [Group H]

theorem inner_mem_iff (S : Subgroup G) (g : G) (hg : g∈S) (y : G) :
    g*y*g⁻¹∈S ↔ y∈S := by
  constructor
  · intro h
    have ht := S.mul_mem (S.mul_mem (S.inv_mem hg) h) hg
    have he : g⁻¹*(g*y*g⁻¹)*g=y := by group
    rw [he] at ht
    exact ht
  · intro h
    exact S.mul_mem (S.mul_mem hg h) (S.inv_mem hg)

theorem image_stable (q : G →* H) (S : Subgroup G) (a : MulAut G) (b : MulAut H)
    (ha : ∀g,g∈S ↔a g∈S) (hs : ∀g,b (q g)=q (a g)) (y : H) :
    y∈S.map q ↔ b y∈S.map q := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨a g,(ha g).mp hg,(hs g).symm⟩
  · rintro ⟨g,hg,he⟩
    refine ⟨a.symm g,?_,?_⟩
    · apply (ha (a.symm g)).mpr
      simpa only [MulEquiv.apply_symm_apply,SetLike.mem_coe] using hg
    · apply b.injective
      rw [hs,MulEquiv.apply_symm_apply]
      exact he

theorem conj_commutes_of_fixed (f : MulAut G) (g : G) (hg : f g=g) :
    Commute (MulAut.conj g) f := by
  apply MulEquiv.ext
  intro y
  change g*f y*g⁻¹=f (g*y*g⁻¹)
  rw [map_mul,map_mul,map_inv,hg]

end Group

section Matrix
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem conj_scalar (z : Lˣ) : MulAut.conj (GeneralLinearGroup.scalar I z)=1 := by
  apply MulEquiv.ext
  intro y
  change GeneralLinearGroup.scalar I z*y*(GeneralLinearGroup.scalar I z)⁻¹=y
  rw [GeneralLinearGroup.scalar_commute]
  group

theorem conj_eq_of_projective_eq (g h : GeneralLinearGroup I L)
    (he : ProjGenLinGroup.mk g=ProjGenLinGroup.mk h) : MulAut.conj g=MulAut.conj h := by
  obtain ⟨z,hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  rw [←hz,map_mul,conj_scalar,mul_one]

theorem conj_commutes_of_projective_fixed (f : MulAut (GeneralLinearGroup I L))
    (g : GeneralLinearGroup I L) (hg : ProjGenLinGroup.mk (f g)=ProjGenLinGroup.mk g) :
    Commute (MulAut.conj g) f := by
  have he := conj_eq_of_projective_eq I L (f g) g hg
  apply MulEquiv.ext
  intro y
  change g*f y*g⁻¹=f (g*y*g⁻¹)
  rw [map_mul,map_mul,map_inv]
  exact (congrArg (fun a : MulAut (GeneralLinearGroup I L) => a (f y)) he).symm

theorem block_product_inner (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
    (l : GeneralLinearGroup I L) (hl : l∈centralizer I w L) (y : GeneralLinearGroup I L) :
    (l*permutationUnit L e)*y*(l*permutationUnit L e)⁻¹∈centralizer I w L ↔
      y∈centralizer I w L := by
  have hh : (l*permutationUnit L e)*y*(l*permutationUnit L e)⁻¹=
      l*(permutationUnit L e*y*(permutationUnit L e)⁻¹)*l⁻¹ := by group
  rw [hh,inner_mem_iff _ l hl,←BlockReversalMatrixTransportR7.reindex_conjugation]
  exact WeightCentralizerSemilinearR6.reindex_mem I w L e he y

end Matrix

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L)

theorem matrixWord_inner (l : MatrixGL L D.n) (e : Equiv.Perm (Fin D.n)) :
    matrixWord F L D l e false (RingEquiv.refl L)=MulAut.conj (l*permutationUnit L e) := by
  apply MulEquiv.ext
  intro y
  change l*(WeightCentralizerSemilinearR6.reindex (Fin D.n) L e y)*l⁻¹=_
  rw [BlockReversalMatrixTransportR7.reindex_conjugation]
  change l*(permutationUnit L e*y*(permutationUnit L e)⁻¹)*l⁻¹=
    (l*permutationUnit L e)*y*(l*permutationUnit L e)⁻¹
  group

theorem semisimple_conjugate (s x : PGL L D.n) (hs : semisimple F L D s) :
    semisimple F L D (x⁻¹*s*x) := by
  obtain ⟨k,u,hk⟩ := hs
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  refine ⟨g⁻¹*k,u,?_⟩
  rw [hk]
  simp only [map_mul,map_inv]
  group

end Feit.ClassicalBlockInnerGeometryR7
