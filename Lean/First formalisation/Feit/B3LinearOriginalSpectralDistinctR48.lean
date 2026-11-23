import Feit.MatrixProductConstituentRangesR2
import Feit.RepresentationLiteralRangeCornerR14
import Feit.CharacterEquivalence

/-! Distinct original B3 shapes are separated by the SAME corrected central
operator. Its different scalar values force every cross-corner to vanish;
we reuse the existing range-Hom theorem to distinguish the actual characters.
This is the step needed to combine the three already constructed sign pairs,
not a new abstract character classification. The actual six projector/eigenvalue
identification and exhaustion remain in the original-family caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSpectralDistinctR48
open Representation RepresentationIdempotentCornerR2 RepresentationLiteralRangeCornerR14

section Algebra
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem scalar_cross_zero (z e d : A) (a b : K)
    (hz : ∀ x : A, Commute z x)
    (he : z*e=a • e) (hd : z*d=b • d) (hab : a ≠ b) (x : A) :
    d*x*e=0 := by
  have hh : a • (d*x*e)=b • (d*x*e) := by
    calc
      _ = d*x*(a • e) := by simp only [mul_smul_comm,mul_assoc]
      _ = d*x*(z*e) := by rw [he]
      _ = (d*z)*x*e := by rw [mul_assoc d x,← mul_assoc x z,← (hz x).eq]; simp only [mul_assoc]
      _ = (z*d)*x*e := by rw [(hz d).eq]
      _ = b • (d*x*e) := by rw [hd]; simp only [smul_mul_assoc]
  have hs : (a-b) • (d*x*e)=0 := by rw [sub_smul,hh,sub_self]
  exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hab)
end Algebra

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (rho : Representation ℂ G V)
  (e d z : IntertwiningMap rho rho)
  (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
  (a b : ℂ) (hab : a ≠ b)
  (hz : ∀ x : IntertwiningMap rho rho, Commute z x)
  (hze : z*e=a • e) (hzd : z*d=b • d)
  [IsIrreducible e.range.toRepresentation] [IsIrreducible d.range.toRepresentation]

include he hd hab hz hze hzd in
theorem original_spectral_characters_distinct :
    e.range.toRepresentation.character ≠ d.range.toRepresentation.character := by
  intro hchar
  obtain ⟨E⟩ := Feit.nonempty_representationEquiv_of_character_eq
    e.range.toRepresentation d.range.toRepresentation hchar
  let A := IntertwiningMap.equivAlgEnd rho
  have hcentral (x : Module.End (MonoidAlgebra ℂ G) rho.asModule) : Commute (A z) x := by
    obtain ⟨y,rfl⟩ := A.surjective x
    change A z * A y = A y * A z
    simpa only [map_mul] using congrArg A (hz y).eq
  have hleft : A z * A e = a • A e := by simpa only [map_mul,map_smul] using congrArg A hze
  have hright : A z * A d = b • A d := by simpa only [map_mul,map_smul] using congrArg A hzd
  have hcross (x : Module.End (MonoidAlgebra ℂ G) rho.asModule) : A d*x*A e=0 :=
    scalar_cross_zero (A z) (A e) (A d) a b hcentral hleft hright hab x
  let Le := moduleRangeEquiv rho e
  let Ld := moduleRangeEquiv rho d
  let f : Range rho e →ₗ[MonoidAlgebra ℂ G] Range rho d :=
    Ld.toLinearMap.comp ((IntertwiningMap.equivLinearMapAsModule
      e.range.toRepresentation d.range.toRepresentation E.toIntertwiningMap).comp Le.symm.toLinearMap)
  have hf : f=0 := MatrixProductConstituentRangesR2.rangeHom_eq_zero_of_cross_corner
    (A e) (A d) (moduleEnd_idempotent rho e he) (moduleEnd_idempotent rho d hd) hcross f
  letI : Nontrivial e.range.toRepresentation.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) e.range.toRepresentation.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : e.range.toRepresentation.asModule)
  have hh := LinearMap.congr_fun hf (Le x)
  change Ld (E (Le.symm (Le x)))=0 at hh
  rw [Le.symm_apply_apply] at hh
  have hE : E x=0 := Ld.injective (hh.trans Ld.map_zero.symm)
  exact hx (E.injective (hE.trans E.map_zero.symm))

end Feit.B3LinearOriginalSpectralDistinctR48
