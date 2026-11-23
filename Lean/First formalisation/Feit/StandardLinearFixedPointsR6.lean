import Feit.FiniteClassicalLangStatementR6
import Feit.LangFixedTransporterR3
import Feit.StandardLinearAutomorphismsR3

/-! Literal finite-field descent for the standard q-Frobenius fixed group.
The GL equivalence reuses the existing entrywise finite-field descent. Its
determinant-one restriction is the original SL, with the same coefficient
embedding and commuting inclusion. Rank zero is included. Only the actual
Frobenius action is used; no Lang statement or algebraic closure is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearFixedPointsR6
open Matrix FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

def fixedGL : Subgroup (GeneralLinearGroup (Fin n) L) :=
  LangFixedTransporterR3.fixedSubgroup (linearFrobenius F L n)

theorem mem_fixedGL (g : GeneralLinearGroup (Fin n) L) :
    g ∈ fixedGL F L n ↔ linearFrobenius F L n g = g := Iff.rfl

def equiv : GeneralLinearGroup (Fin n) F ≃* fixedGL F L n :=
  generalLinearFixedEquiv F L

@[simp] theorem equiv_toGL (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n g).val = unitEmbedding (algebraMap F L) g := rfl

@[simp] theorem equiv_val (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n g).val.val = g.val.map (algebraMap F L) := rfl

@[simp] theorem equiv_inv (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n g).val.inv = g.inv.map (algebraMap F L) := rfl

theorem equiv_det (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n g).val.val.det = algebraMap F L g.val.det := by
  rw [equiv_val]
  exact ((algebraMap F L).map_det g.val).symm

theorem equiv_det_unit (g : GeneralLinearGroup (Fin n) F) :
    GeneralLinearGroup.det (equiv F L n g).val =
      Units.map (algebraMap F L).toMonoidHom (GeneralLinearGroup.det g) :=
  Units.ext (equiv_det F L n g)

theorem equiv_det_one_iff (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n g).val.val.det = 1 ↔ g.val.det = 1 := by
  rw [equiv_det, ← map_one (algebraMap F L)]
  exact (algebraMap F L).injective.eq_iff

theorem equiv_symm_embedding (g : fixedGL F L n) :
    unitEmbedding (algebraMap F L) ((equiv F L n).symm g) = g.val :=
  congrArg Subtype.val ((equiv F L n).apply_symm_apply g)

def fixedSL : Subgroup (GeneralLinearGroup (Fin n) L) :=
  fixedGL F L n ⊓ (GeneralLinearGroup.det (n := Fin n) (R := L)).ker

theorem mem_fixedSL (g : GeneralLinearGroup (Fin n) L) :
    g ∈ fixedSL F L n ↔ g ∈ fixedGL F L n ∧ g.val.det = 1 := by
  simp only [fixedSL, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff]
  rfl

def toFixedGL : fixedSL F L n →* fixedGL F L n where
  toFun g := ⟨g.val, g.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def specialHom : SpecialLinearGroup (Fin n) F →* fixedSL F L n where
  toFun g := ⟨(equiv F L n (SpecialLinearGroup.toGL g)).val,
    (mem_fixedSL F L n _).mpr
      ⟨(equiv F L n (SpecialLinearGroup.toGL g)).property,
        (equiv_det_one_iff F L n _).mpr g.property⟩⟩
  map_one' := by
    apply Subtype.ext
    exact congrArg (fun u : fixedGL F L n => u.val)
      (map_one ((equiv F L n).toMonoidHom.comp SpecialLinearGroup.toGL))
  map_mul' g h := by
    apply Subtype.ext
    exact congrArg (fun u : fixedGL F L n => u.val)
      (map_mul ((equiv F L n).toMonoidHom.comp SpecialLinearGroup.toGL) g h)

theorem specialHom_bijective : Function.Bijective (specialHom F L n) := by
  constructor
  · intro g h he
    apply SpecialLinearGroup.toGL_injective
    apply (equiv F L n).injective
    apply Subtype.ext
    exact congrArg (fun u : fixedSL F L n => u.val) he
  · intro g
    let u := (equiv F L n).symm (toFixedGL F L n g)
    have hu : u.val.det = 1 := by
      apply (equiv_det_one_iff F L n u).mp
      change ((equiv F L n) ((equiv F L n).symm (toFixedGL F L n g))).val.val.det = 1
      rw [MulEquiv.apply_symm_apply]
      exact ((mem_fixedSL F L n g.val).mp g.property).2
    let v : SpecialLinearGroup (Fin n) F := ⟨u.val, hu⟩
    have hv : SpecialLinearGroup.toGL v = u := Units.ext rfl
    refine ⟨v, ?_⟩
    apply Subtype.ext
    change (equiv F L n (SpecialLinearGroup.toGL v)).val = g.val
    rw [hv]
    exact congrArg Subtype.val ((equiv F L n).apply_symm_apply (toFixedGL F L n g))

def specialEquiv : SpecialLinearGroup (Fin n) F ≃* fixedSL F L n :=
  MulEquiv.ofBijective (specialHom F L n) (specialHom_bijective F L n)

@[simp] theorem specialEquiv_toGL (g : SpecialLinearGroup (Fin n) F) :
    (specialEquiv F L n g).val =
      unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g) := rfl

@[simp] theorem specialEquiv_val (g : SpecialLinearGroup (Fin n) F) :
    (specialEquiv F L n g).val.val = (g : Matrix (Fin n) (Fin n) F).map (algebraMap F L) := rfl

@[simp] theorem specialEquiv_inclusion (g : SpecialLinearGroup (Fin n) F) :
    toFixedGL F L n (specialEquiv F L n g) =
      equiv F L n (SpecialLinearGroup.toGL g) := rfl

theorem specialEquiv_original_map (g : SpecialLinearGroup (Fin n) F) :
    (specialEquiv F L n g).val =
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap F L) g) := by
  apply Units.ext
  rfl

end Feit.StandardLinearFixedPointsR6
