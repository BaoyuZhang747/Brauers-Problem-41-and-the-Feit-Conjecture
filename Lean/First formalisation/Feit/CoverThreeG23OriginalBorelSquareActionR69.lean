import Feit.CoverThreeG23OriginalBorelProductR69
import Feit.SL2BruhatCoordinatesR19
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Algebra.Field.ZMod

/-! The literal standard Borel in the SAME PSL2(13) coordinate model.
The published subgroup/cover and chosen model identification remain explicit.
The factorization, faithful additive subgroup and six square multipliers below
are original deductions; none is a reference-input hypothesis. -/

noncomputable section
namespace Feit.CoverThreeG23OriginalBorelSquareActionR69

open Matrix
open scoped MatrixGroups

local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev F13 := ZMod 13
abbrev SL13 := Matrix.SpecialLinearGroup (Fin 2) F13
abbrev PSL13 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F13

def quotientMap : SL13 →* PSL13 :=
  QuotientGroup.mk' (Subgroup.center SL13)

/-- Lower-left zero is the actual upper-triangular matrix condition. -/
def upperBorel : Subgroup SL13 where
  carrier := {g | g 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change g 1 0 = 0 at hg
    change h 1 0 = 0 at hh
    have hentry : (g * h : SL13) 1 0 = g 1 0 * h 0 0 + g 1 1 * h 1 0 :=
      (Matrix.two_mul_expl (g : Matrix (Fin 2) (Fin 2) F13)
        (h : Matrix (Fin 2) (Fin 2) F13)).2.2.1
    exact hentry.trans (by rw [hg, hh, zero_mul, mul_zero, zero_add])
  inv_mem' := by
    intro g hg
    change g 1 0 = 0 at hg
    change (g⁻¹ : SL13) 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl]
    change -(g 1 0) = 0
    exact neg_eq_zero.mpr hg

private theorem upper_mem (x : F13) :
    SL2BruhatCoordinatesR19.upper x ∈ upperBorel := by
  change (SL2BruhatCoordinatesR19.upper x : Matrix (Fin 2) (Fin 2) F13) 1 0 = 0
  rw [SL2BruhatCoordinatesR19.upper_coe]
  rfl

private theorem diagonal_mem (t : F13) (ht : t ≠ 0) :
    SL2BruhatCoordinatesR19.diagonal t ht ∈ upperBorel := by
  change (SL2BruhatCoordinatesR19.diagonal t ht : Matrix (Fin 2) (Fin 2) F13) 1 0 = 0
  rw [SL2BruhatCoordinatesR19.diagonal_coe]
  rfl

variable {Q : Type} [Group Q]

/-- The map is fixed by the SAME original coordinate identification. -/
def coordinateMap (eQ : Q ≃* PSL13) : SL13 →* Q :=
  eQ.symm.toMonoidHom.comp quotientMap

def borel (eQ : Q ≃* PSL13) : Subgroup Q :=
  upperBorel.map (coordinateMap eQ)

theorem borel_eq_nested_map (eQ : Q ≃* PSL13) :
    borel eQ = (upperBorel.map quotientMap).map eQ.symm.toMonoidHom :=
  (Subgroup.map_map (K := upperBorel) eQ.symm.toMonoidHom quotientMap).symm

def unipotent (eQ : Q ≃* PSL13) : Multiplicative F13 →* borel eQ :=
  ((coordinateMap eQ).comp (SL2BruhatCoordinatesR19.upperHom (k := F13))).codRestrict
    (borel eQ) (fun x => Subgroup.mem_map.mpr
      ⟨SL2BruhatCoordinatesR19.upperHom x,
        by simpa only [SL2BruhatCoordinatesR19.upperHom_apply] using upper_mem x.toAdd,
        rfl⟩)

@[simp] theorem unipotent_val (eQ : Q ≃* PSL13) (x : Multiplicative F13) :
    (unipotent eQ x : Q) = coordinateMap eQ (SL2BruhatCoordinatesR19.upper x.toAdd) := by
  change coordinateMap eQ (SL2BruhatCoordinatesR19.upperHom x) = _
  rw [SL2BruhatCoordinatesR19.upperHom_apply]

def diagonalElement (eQ : Q ≃* PSL13) (t : F13) (ht : t ≠ 0) : borel eQ :=
  ⟨coordinateMap eQ (SL2BruhatCoordinatesR19.diagonal t ht),
    Subgroup.mem_map.mpr ⟨_, diagonal_mem t ht, rfl⟩⟩

@[simp] theorem diagonalElement_val (eQ : Q ≃* PSL13) (t : F13) (ht : t ≠ 0) :
    (diagonalElement eQ t ht : Q) =
      coordinateMap eQ (SL2BruhatCoordinatesR19.diagonal t ht) := rfl

theorem unipotent_injective (eQ : Q ≃* PSL13) :
    Function.Injective (unipotent eQ) := by
  apply (injective_iff_map_eq_one (unipotent eQ)).mpr
  intro x hx
  have hQ : coordinateMap eQ (SL2BruhatCoordinatesR19.upper x.toAdd) = 1 := by
    simpa only [unipotent_val, Subgroup.coe_one] using
      congrArg (fun b : borel eQ => (b : Q)) hx
  have hP : quotientMap (SL2BruhatCoordinatesR19.upper x.toAdd) = 1 :=
    eQ.symm.injective (hQ.trans (map_one eQ.symm).symm)
  have hc : SL2BruhatCoordinatesR19.upper x.toAdd ∈ Subgroup.center SL13 :=
    (QuotientGroup.eq_one_iff _).mp hP
  have hz : x.toAdd = 0 :=
    (SpecialLinearGroup.transvection_mem_center_iff
      (show (0 : Fin 2) ≠ 1 by decide) x.toAdd).mp hc
  exact Multiplicative.toAdd.injective hz

theorem diagonal_conjugates (eQ : Q ≃* PSL13) (t : F13) (ht : t ≠ 0) (x : F13) :
    diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x) *
        (diagonalElement eQ t ht)⁻¹ =
      unipotent eQ (Multiplicative.ofAdd (t ^ 2 * x)) := by
  apply Subtype.ext
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, diagonalElement_val,
    unipotent_val, _root_.toAdd_ofAdd, map_mul, map_inv] using
      congrArg (coordinateMap eQ)
        (SL2BruhatCoordinatesR19.diagonal_upper_conjugate t ht x)

theorem borel_factorization (eQ : Q ≃* PSL13) (d : borel eQ) :
    ∃ (t : F13) (ht : t ≠ 0) (x : F13),
      d = diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x) := by
  obtain ⟨g, hg, hgd⟩ := Subgroup.mem_map.mp d.property
  have hg0 : g 1 0 = 0 := hg
  refine ⟨g 0 0, SL2BruhatCoordinatesR19.upper_left_ne_zero g hg0,
    g 0 1 / g 0 0, ?_⟩
  apply Subtype.ext
  change (d : Q) = _
  rw [← hgd]
  simpa only [Subgroup.coe_mul, diagonalElement_val, unipotent_val,
    _root_.toAdd_ofAdd, map_mul] using
      congrArg (coordinateMap eQ) (SL2BruhatCoordinatesR19.upper_decomposition g hg0)

theorem borel_conjugates (eQ : Q ≃* PSL13) (d : borel eQ) :
    ∃ (t : F13) (_ : t ≠ 0), ∀ x : F13,
      d * unipotent eQ (Multiplicative.ofAdd x) * d⁻¹ =
        unipotent eQ (Multiplicative.ofAdd (t ^ 2 * x)) := by
  obtain ⟨t, ht, y, rfl⟩ := borel_factorization eQ d
  refine ⟨t, ht, ?_⟩
  intro x
  have hc : unipotent eQ (Multiplicative.ofAdd y) *
      unipotent eQ (Multiplicative.ofAdd x) *
      (unipotent eQ (Multiplicative.ofAdd y))⁻¹ =
      unipotent eQ (Multiplicative.ofAdd x) := by
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    exact mul_inv_cancel_comm _ _
  calc
    (diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd y)) *
        unipotent eQ (Multiplicative.ofAdd x) *
        (diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd y))⁻¹ =
        diagonalElement eQ t ht *
          (unipotent eQ (Multiplicative.ofAdd y) * unipotent eQ (Multiplicative.ofAdd x) *
            (unipotent eQ (Multiplicative.ofAdd y))⁻¹) * (diagonalElement eQ t ht)⁻¹ := by
      simp only [_root_.mul_inv_rev, mul_assoc]
    _ = diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x) *
        (diagonalElement eQ t ht)⁻¹ := by rw [hc]
    _ = unipotent eQ (Multiplicative.ofAdd (t ^ 2 * x)) := diagonal_conjugates eQ t ht x

/-- The six multipliers are computed inside the kernel, not supplied as data. -/
def squareMultipliers : Finset F13 := {1, 3, 4, 9, 10, 12}

theorem square_iff_mem : ∀ a : F13,
    (∃ t : F13, t ≠ 0 ∧ t ^ 2 = a) ↔ a ∈ squareMultipliers := by decide

theorem squareMultipliers_card : squareMultipliers.card = 6 := by decide

theorem multiplier_iff (eQ : Q ≃* PSL13) (a : F13) :
    (∃ d : borel eQ, ∀ x : F13,
      d * unipotent eQ (Multiplicative.ofAdd x) * d⁻¹ =
        unipotent eQ (Multiplicative.ofAdd (a * x))) ↔ a ∈ squareMultipliers := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨t, ht, hdt⟩ := borel_conjugates eQ d
    have hu := (unipotent_injective eQ) ((hdt 1).symm.trans (hd 1))
    have ha : t ^ 2 = a := by
      simpa only [_root_.toAdd_ofAdd, mul_one] using congrArg Multiplicative.toAdd hu
    exact (square_iff_mem a).mp ⟨t, ht, ha⟩
  · intro ha
    obtain ⟨t, ht, hta⟩ := (square_iff_mem a).mpr ha
    refine ⟨diagonalElement eQ t ht, ?_⟩
    intro x
    rw [← hta]
    exact diagonal_conjugates eQ t ht x

/-- Original product and square action on its SAME literal Borel factor.
This adds no section, complement, action or character-value hypothesis. -/
theorem original_borel_product_square_action
    {N A Q T : Type} [Group N] [Group A] [Group Q] [Group T]
    (pi : N →* A) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (hcardZ : Nat.card (Subgroup.center N) = 3)
    (j : Q →* A) (hj : Function.Injective j)
    (C : UniversalPerfectCentralCover T Q)
    (hcardC : Nat.card C.projection.ker = 2) (eQ : Q ≃* PSL13) :
    let D := borel eQ
    let H := (D.map j).comap pi
    ∃ (s : Q →* N) (hZ : Subgroup.center N ≤ H)
      (hD : ∀ b : D, s (b : Q) ∈ H) (e : H ≃* Subgroup.center N × D),
      (∀ u, pi (s u) = j u) ∧ Function.Injective s ∧
      (∀ z : Subgroup.center N, e ⟨z, hZ z.property⟩ = (z, 1)) ∧
      (∀ b : D, e ⟨s (b : Q), hD b⟩ = (1, b)) ∧
      (∀ (z : Subgroup.center N) (b : D),
        (e.symm (z, b) : N) = (z : N) * s (b : Q)) ∧
      Function.Injective (unipotent eQ) ∧
      (∀ d : D, ∃ (t : F13) (ht : t ≠ 0) (x : F13),
        d = diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x)) ∧
      (∀ (t : F13) (ht : t ≠ 0) (x : F13),
        diagonalElement eQ t ht * unipotent eQ (Multiplicative.ofAdd x) *
            (diagonalElement eQ t ht)⁻¹ =
          unipotent eQ (Multiplicative.ofAdd (t ^ 2 * x))) ∧
      (∀ a : F13, (∃ d : D, ∀ x : F13,
        d * unipotent eQ (Multiplicative.ofAdd x) * d⁻¹ =
          unipotent eQ (Multiplicative.ofAdd (a * x))) ↔ a ∈ squareMultipliers) ∧
      squareMultipliers.card = 6 := by
  intro D H
  obtain ⟨s, hZ, hD, e, hs, hsi, heZ, heD, heInv⟩ :=
    CoverThreeG23OriginalBorelProductR69.original_borel_product
      pi hpi hker hcardZ j hj C hcardC D
  exact ⟨s, hZ, hD, e, hs, hsi, heZ, heD, heInv, unipotent_injective eQ,
    borel_factorization eQ, diagonal_conjugates eQ, multiplier_iff eQ,
    squareMultipliers_card⟩

end Feit.CoverThreeG23OriginalBorelSquareActionR69
