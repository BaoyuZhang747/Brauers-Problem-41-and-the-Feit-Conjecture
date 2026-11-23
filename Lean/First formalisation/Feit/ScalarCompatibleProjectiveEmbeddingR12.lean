import Feit.TypeAProjectiveDiagonalEmbeddingR8

/-! An actual faithful matrix-valued homomorphism of the full diagonal
tuple group descends through its entire common-scalar subgroup. The result
is an injective homomorphism into matrix PGL, with the original matrix
values retained. No scheme quotient or geometric coverage is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.ScalarCompatibleProjectiveEmbeddingR12
open Matrix TypeADiagonalTorusRepresentationR8

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
variable (f : (I → Lˣ) →* GeneralLinearGroup I L)
  (hscalar : ∀ c : Lˣ, f (commonScalar I Lˣ c) = GeneralLinearGroup.scalar I c)

def embedding : ProjectiveDiagonal I Lˣ →* ProjGenLinGroup I L :=
  QuotientGroup.lift _ (ProjGenLinGroup.mk.comp f) (by
    rintro _ ⟨c, rfl⟩
    change ProjGenLinGroup.mk (f (commonScalar I Lˣ c)) = 1
    rw [hscalar, ProjGenLinGroup.mk_scalar])

theorem embedding_mk (t : I → Lˣ) :
    embedding I L f hscalar (QuotientGroup.mk' (commonScalar I Lˣ).range t) =
      ProjGenLinGroup.mk (f t) := rfl

theorem embedding_injective (hf : Function.Injective f) :
    Function.Injective (embedding I L f hscalar) := by
  intro x y h
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range y
  obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  have ht : t * commonScalar I Lˣ c = u := by
    apply hf
    rw [map_mul, hscalar]
    exact hc
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨c⁻¹, ?_⟩
  funext i
  have hi : t i * c = u i := congrFun ht i
  change c⁻¹ = t i / u i
  rw [← hi]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

end Feit.ScalarCompatibleProjectiveEmbeddingR12
