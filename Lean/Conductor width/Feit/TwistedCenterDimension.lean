import Feit.TwistedCenter
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coordinates and dimension of the twisted algebra center

The actual center is linearly equivalent to functions on the radical, by
restricting the unique coefficients and extending them by zero. This proves
its dimension without any simple-algebra decomposition theorem.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction
attribute [local instance] Classical.propDecidable

variable {P K : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Field K]

/-- Extend actual radical-indexed coefficients by zero. -/
def extendRadical (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (a : radical f hf → K) (x : P) : K :=
  if hx : x ∈ radical f hf then a ⟨x, hx⟩ else 0

omit [Fintype P] [DecidableEq P] in
@[simp] theorem extendRadical_apply (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (a : radical f hf → K) (x : radical f hf) : extendRadical f hf a x = a x := by
  simp [extendRadical, x.property]

omit [Fintype P] [DecidableEq P] in
theorem extendRadical_zero_off (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (a : radical f hf → K) (x : P) (hx : x ∉ radical f hf) :
    extendRadical f hf a x = 0 := by simp [extendRadical, hx]

def centerCoordinates (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) :
    Subalgebra.center K (algebra f hf hn) →ₗ[K] (radical f hf → K) where
  toFun z x := z.val.val x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem centerCoordinates_injective (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) : Function.Injective (centerCoordinates f hf hn) := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ h
  obtain ⟨a, rfl⟩ := element_surjective f hf hn A
  obtain ⟨b, rfl⟩ := element_surjective f hf hn B
  have ha := (element_mem_center_iff_zero_off_radical f hf hn a).mp hA
  have hb := (element_mem_center_iff_zero_off_radical f hf hn b).mp hB
  apply Subtype.ext
  apply congrArg (element f hf hn)
  funext x
  by_cases hx : x ∈ radical f hf
  · have hh := congrArg (fun v : radical f hf → K => v ⟨x, hx⟩) h
    change encode f a x 1 = encode f b x 1 at hh
    simpa only [encode_first_column f hn] using hh
  · rw [ha x hx, hb x hx]

theorem centerCoordinates_surjective (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) : Function.Surjective (centerCoordinates f hf hn) := by
  intro a
  refine ⟨⟨element f hf hn (extendRadical f hf a), ?_⟩, ?_⟩
  · exact (element_mem_center_iff_zero_off_radical f hf hn _).mpr
      (extendRadical_zero_off f hf a)
  · funext x
    change encode f (extendRadical f hf a) x 1 = a x
    rw [encode_first_column f hn, extendRadical_apply]

/-- The center's radical coordinates are an actual linear equivalence. -/
def centerCoordinateEquiv (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) :
    Subalgebra.center K (algebra f hf hn) ≃ₗ[K] (radical f hf → K) :=
  LinearEquiv.ofBijective (centerCoordinates f hf hn)
    ⟨centerCoordinates_injective f hf hn, centerCoordinates_surjective f hf hn⟩

/-- The algebra dimension equals the actual group order. -/
theorem finrank_algebra (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) :
    Module.finrank K (algebra f hf hn) = Fintype.card P := by
  rw [← (coordinateEquiv f hf hn).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The center dimension equals the actual radical order. -/
theorem finrank_center (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) :
    Module.finrank K (Subalgebra.center K (algebra f hf hn)) = Fintype.card (radical f hf) := by
  rw [(centerCoordinateEquiv f hf hn).finrank_eq, Module.finrank_fintype_fun_eq_card]

end Feit.TwistedGroupAlgebra
