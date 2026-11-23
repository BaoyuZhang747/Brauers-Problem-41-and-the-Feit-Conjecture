import Feit.CenteredBlockScalarCentralizerR3
import Mathlib.Algebra.Group.Pi.Units

/-! An explicit product-of-units parametrization of the actual invertible
degree-zero Jordan centralizer. This is a group-level statement; it does not
assert algebraic connectedness or a Lang descent theorem. -/

noncomputable section
namespace Feit.CenteredInvertibleCentralizerR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2 CenteredBlockScalarCentralizerR3
variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
variable (lengths : S → ℕ)

def scalarUnit (c : S → Kˣ) : (Matrix (Index lengths) (Index lengths) K)ˣ where
  val := blockScalar lengths (fun s => (c s : K))
  inv := blockScalar lengths (fun s => ((c s)⁻¹ : Kˣ))
  val_inv := by
    rw [← blockScalar_mul]
    have h : (fun s => (c s : K)) * (fun s => (((c s)⁻¹ : Kˣ) : K)) = 1 := by
      funext s
      exact Units.val_inv (c s)
    rw [h, blockScalar_one]
  inv_val := by
    rw [← blockScalar_mul]
    have h : (fun s => (((c s)⁻¹ : Kˣ) : K)) * (fun s => (c s : K)) = 1 := by
      funext s
      exact Units.inv_val (c s)
    rw [h, blockScalar_one]

@[simp] theorem scalarUnit_val (c : S → Kˣ) :
    (scalarUnit lengths c).val = blockScalar lengths (fun s => (c s : K)) := rfl

def scalarUnitHom : (S → Kˣ) →* (Matrix (Index lengths) (Index lengths) K)ˣ where
  toFun := scalarUnit lengths
  map_one' := by
    apply Units.ext
    change blockScalar lengths (1 : S → K) = 1
    exact blockScalar_one lengths
  map_mul' c d := by
    apply Units.ext
    change blockScalar lengths ((fun s => (c s : K)) * (fun s => (d s : K))) = _
    exact blockScalar_mul lengths (fun s => (c s : K)) (fun s => (d s : K))

theorem scalarUnitHom_injective (hp : ∀ s, 0 < lengths s) :
    Function.Injective (scalarUnitHom (K := K) lengths) := by
  intro c d h
  have hv : blockScalar lengths (fun s => (c s : K)) =
      blockScalar lengths (fun s => (d s : K)) := congrArg Units.val h
  have he := blockScalar_injective lengths hp hv
  funext s
  apply Units.ext
  exact congrFun he s

theorem isUnit_blockScalar_iff (hp : ∀ s, 0 < lengths s) (c : S → K) :
    IsUnit (blockScalar lengths c) ↔ ∀ s, IsUnit (c s) := by
  rw [blockScalar_eq_diagonal, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  exact ⟨fun h s => h ⟨s,⟨0,hp s⟩⟩,fun h i => h i.1⟩

theorem exists_scalar_units (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (u : (Matrix (Index lengths) (Index lengths) K)ˣ)
    (hg : u.val ∈ grade K (weights lengths) 0)
    (hc : shiftOperator lengths K * u.val = u.val * shiftOperator lengths K) :
    ∃ c : S → Kˣ, u = scalarUnitHom lengths c := by
  obtain ⟨c,he⟩ := (mem_grade_and_commutes_iff lengths hl u.val).mp ⟨hg,hc⟩
  have hu : IsUnit (blockScalar lengths c) := he ▸ u.isUnit
  have hcunits := (isUnit_blockScalar_iff lengths hp c).mp hu
  refine ⟨fun s => (hcunits s).unit,?_⟩
  apply Units.ext
  change u.val = blockScalar lengths (fun s => ((hcunits s).unit : K))
  simpa only [IsUnit.unit_spec] using he

set_option maxHeartbeats 1000000 in
theorem mem_range_iff (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    u ∈ (scalarUnitHom (K := K) lengths).range ↔
      u.val ∈ grade K (weights lengths) 0 ∧
      shiftOperator lengths K * u.val = u.val * shiftOperator lengths K := by
  constructor
  · rintro ⟨c,rfl⟩
    change blockScalar lengths (fun s => (c s : K)) ∈ _ ∧ _
    exact ⟨blockScalar_mem_grade lengths (fun s => (c s : K)),
      blockScalar_commutes lengths (fun s => (c s : K))⟩
  · rintro ⟨hg,hc⟩
    obtain ⟨c,hc'⟩ := exists_scalar_units lengths hl hp u hg hc
    exact ⟨c,hc'.symm⟩

theorem det_scalarUnit (c : S → Kˣ) :
    (scalarUnit lengths c).val.det = ∏ s, (c s : K) ^ lengths s := by
  change (blockScalar lengths (fun s => (c s : K))).det = _
  exact det_blockScalar lengths (fun s => (c s : K))

end Feit.CenteredInvertibleCentralizerR3
