import Feit.TypeADiagonalTorusRepresentationR8
import Feit.ProjectiveDiagonalMultiplicityR8
import Feit.ProjectiveMatrixFrobeniusR7

/-! The literal common-scalar quotient of diagonal tuples embeds in actual
matrix PGL. Its image is exactly the diagonal projective subgroup. The
existing character-lattice parametrization and coefficient/graph/reindex
operations retain their actual matrix values. These are geometric-point
carrier statements, not a new duality or rational-series assertion. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveDiagonalEmbeddingR8
open Matrix TypeADiagonalTorusRepresentationR8 ProjectiveDiagonalCentralizerR6
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def diagonalHom : (I→Lˣ)→*GeneralLinearGroup I L where
  toFun := diagonalUnit L I
  map_one' := by
    apply Units.ext
    change Matrix.diagonal (fun _ : I => (1:L))=1
    exact Matrix.diagonal_one
  map_mul' t u := by
    apply Units.ext
    change Matrix.diagonal (fun i => ((t i*u i:Lˣ):L))=
      Matrix.diagonal (fun i => (t i:L))*Matrix.diagonal (fun i => (u i:L))
    rw [Matrix.diagonal_mul_diagonal]
    rfl

@[simp] theorem diagonalHom_scalar (c : Lˣ) :
    diagonalHom I L (commonScalar I Lˣ c)=GeneralLinearGroup.scalar I c := by
  apply Units.ext
  rfl

def projectiveTuple : (I→Lˣ)→*ProjGenLinGroup I L :=
  ProjGenLinGroup.mk.comp (diagonalHom I L)

def embedding : ProjectiveDiagonal I Lˣ→*ProjGenLinGroup I L :=
  QuotientGroup.lift _ (projectiveTuple I L) (by
    rintro _ ⟨c,rfl⟩
    change ProjGenLinGroup.mk (diagonalHom I L (commonScalar I Lˣ c))=1
    rw [diagonalHom_scalar,ProjGenLinGroup.mk_scalar])

@[simp] theorem embedding_mk (t : I→Lˣ) :
    embedding I L (QuotientGroup.mk' (commonScalar I Lˣ).range t)=
      ProjGenLinGroup.mk (diagonalUnit L I t) := rfl

theorem embedding_injective : Function.Injective (embedding I L) := by
  intro x y h
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range y
  obtain ⟨c,hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  change diagonalUnit L I t*GeneralLinearGroup.scalar I c=diagonalUnit L I u at hc
  have he (i : I) : t i*c=u i := by
    apply Units.ext
    have hi := congrArg (fun g : GeneralLinearGroup I L => g.val i i) hc
    simpa only [Units.val_mul,diagonalUnit,GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq] using hi
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨c⁻¹,?_⟩
  funext i
  change c⁻¹=t i/u i
  rw [←he i]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm]

def diagonalSubgroup : Subgroup (ProjGenLinGroup I L) := (embedding I L).range

theorem mem_diagonalSubgroup (g : ProjGenLinGroup I L) :
    g∈diagonalSubgroup I L ↔ ∃t : I→Lˣ,ProjGenLinGroup.mk (diagonalUnit L I t)=g := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range x
    exact ⟨t,hx⟩
  · rintro ⟨t,ht⟩
    exact ⟨QuotientGroup.mk' (commonScalar I Lˣ).range t,ht⟩

def diagonalEquiv : ProjectiveDiagonal I Lˣ≃*diagonalSubgroup I L :=
  MulEquiv.ofBijective (embedding I L).rangeRestrict
    ⟨fun x y h => embedding_injective I L (congrArg Subtype.val h),by
      rintro ⟨g,x,hx⟩
      exact ⟨x,Subtype.ext hx⟩⟩

@[simp] theorem diagonalEquiv_val (x : ProjectiveDiagonal I Lˣ) :
    (diagonalEquiv I L x).val=embedding I L x := rfl

/-- The existing integral cocharacter-lattice point parametrization now
has a literal faithful matrix-PGL value. -/
def characterEmbedding (i₀ : I) :
    Multiplicative (TypeADiagonalLatticesR8.Cocharacter I→+Additive Lˣ)→*
      ProjGenLinGroup I L :=
  (embedding I L).comp (projectivePointsEquiv I Lˣ i₀).symm.toMonoidHom

theorem characterEmbedding_injective (i₀ : I) :
    Function.Injective (characterEmbedding I L i₀) :=
  (embedding_injective I L).comp (projectivePointsEquiv I Lˣ i₀).symm.injective

theorem characterEmbedding_evaluation (i₀ : I) (t : I→Lˣ) :
    characterEmbedding I L i₀ (projectiveEvaluationHom I Lˣ t)=
      ProjGenLinGroup.mk (diagonalUnit L I t) := by
  change embedding I L ((projectivePointsEquiv I Lˣ i₀).symm
    ((projectivePointsEquiv I Lˣ i₀) (QuotientGroup.mk' (commonScalar I Lˣ).range t)))=_
  rw [MulEquiv.symm_apply_apply,embedding_mk]

/-- The target coordinate receives the source coordinate indexed by e^-1. -/
def tupleAction (e : Equiv.Perm I) (sigma : MulAut Lˣ) : MulAut (I→Lˣ) where
  toFun t i := sigma (t (e.symm i))
  invFun t i := sigma.symm (t (e i))
  left_inv t := by funext i; simp
  right_inv t := by funext i; simp
  map_mul' t u := by funext i; exact map_mul sigma _ _

@[simp] theorem tupleAction_apply (e : Equiv.Perm I) (sigma : MulAut Lˣ)
    (t : I→Lˣ) (i : I) : tupleAction I L e sigma t i=sigma (t (e.symm i)) := rfl

def quotientActionHom (e : Equiv.Perm I) (sigma : MulAut Lˣ) :
    ProjectiveDiagonal I Lˣ→*ProjectiveDiagonal I Lˣ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (commonScalar I Lˣ).range).comp
    (tupleAction I L e sigma).toMonoidHom) (by
      rintro _ ⟨c,rfl⟩
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨sigma c,rfl⟩)

@[simp] theorem quotientActionHom_mk (e : Equiv.Perm I) (sigma : MulAut Lˣ)
    (t : I→Lˣ) :
    quotientActionHom I L e sigma (QuotientGroup.mk' (commonScalar I Lˣ).range t)=
      QuotientGroup.mk' (commonScalar I Lˣ).range (tupleAction I L e sigma t) := rfl

def quotientAction (e : Equiv.Perm I) (sigma : MulAut Lˣ) :
    MulAut (ProjectiveDiagonal I Lˣ) where
  toFun := quotientActionHom I L e sigma
  invFun := quotientActionHom I L e.symm sigma.symm
  left_inv x := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range x
    change QuotientGroup.mk' _ (tupleAction I L e.symm sigma.symm
      (tupleAction I L e sigma t))=QuotientGroup.mk' _ t
    congr 1
    funext i
    simp
  right_inv x := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range x
    change QuotientGroup.mk' _ (tupleAction I L e sigma
      (tupleAction I L e.symm sigma.symm t))=QuotientGroup.mk' _ t
    congr 1
    funext i
    simp
  map_mul' := (quotientActionHom I L e sigma).map_mul

@[simp] theorem quotientAction_mk (e : Equiv.Perm I) (sigma : MulAut Lˣ)
    (t : I→Lˣ) :
    quotientAction I L e sigma (QuotientGroup.mk' (commonScalar I Lˣ).range t)=
      QuotientGroup.mk' (commonScalar I Lˣ).range (tupleAction I L e sigma t) := rfl

theorem reindex_diagonal (e : Equiv.Perm I) (t : I→Lˣ) :
    WeightCentralizerSemilinearR6.reindex I L e (diagonalUnit L I t)=
      diagonalUnit L I (t ∘ e.symm) := by
  apply Units.ext
  ext i j
  change (Matrix.diagonal (fun k => (t k:L))) (e.symm i) (e.symm j)=
    (Matrix.diagonal (fun k => (t (e.symm k):L))) i j
  by_cases h : i=j
  · subst j; simp
  · simp [Matrix.diagonal_apply,h,e.symm.injective.ne h]

theorem ambient_diagonal (e : Equiv.Perm I) (b : Bool) (f : L≃+*L) (t : I→Lˣ) :
    WeightCentralizerFrobeniusPowerR6.ambient I L e b f (diagonalUnit L I t)=
      diagonalUnit L I (tupleAction I L e (ScalarLabelOptionalFieldR7.unitAction L b f) t) := by
  have he : WeightCentralizerFrobeniusPowerR6.ambient I L e b f (diagonalUnit L I t)=
      WeightCentralizerSemilinearR6.reindex I L e
        (StandardUnitaryMatrixActionsR7.matrixAction L f b (diagonalUnit L I t)) := by
    cases b <;> rfl
  rw [he,ProjectiveDiagonalMultiplicityR8.optional_diagonal,reindex_diagonal]
  rfl

theorem action_embedding (e : Equiv.Perm I) (b : Bool) (f : L≃+*L)
    (x : ProjectiveDiagonal I Lˣ) :
    ProjectiveMatrixFrobeniusR7.action I L e b f (embedding I L x)=
      embedding I L (quotientAction I L e (ScalarLabelOptionalFieldR7.unitAction L b f) x) := by
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range x
  rw [embedding_mk,ProjectiveMatrixFrobeniusR7.action_mk,ambient_diagonal,
    quotientAction_mk,embedding_mk]

theorem action_preserves_diagonal (e : Equiv.Perm I) (b : Bool) (f : L≃+*L)
    (g : ProjGenLinGroup I L) (hg : g∈diagonalSubgroup I L) :
    ProjectiveMatrixFrobeniusR7.action I L e b f g∈diagonalSubgroup I L := by
  obtain ⟨x,rfl⟩ := hg
  exact ⟨quotientAction I L e (ScalarLabelOptionalFieldR7.unitAction L b f) x,
    (action_embedding I L e b f x).symm⟩

end Feit.TypeAProjectiveDiagonalEmbeddingR8
