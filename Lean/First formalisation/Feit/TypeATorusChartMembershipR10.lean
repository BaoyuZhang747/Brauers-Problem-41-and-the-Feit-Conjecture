import Feit.ClassicalDiagonalTorusCoordinatesR7
import Feit.ProjectiveMatrixFrobeniusR7

/-! A genuine field-point chart square with a surjective coordinate map
identifies membership in its two literal conjugated tori. The whole-center
quotient statement is derived from GL witnesses, without fixed lifts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeATorusChartMembershipR10
open Matrix ClassicalBlockRationalDLInterfaceR7
open ProjectiveDiagonalCentralizerR6
variable (L : Type) [Field L] [IsAlgClosed L] (n : ℕ)

theorem mem_iff_coordinates (C g : GeneralLinearGroup (Fin n) L) :
    g∈torusConjugate L n C↔
      ∃u : Fin n→Lˣ,g=C*diagonalUnit L (Fin n) u*C⁻¹ := by
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨u,rfl⟩ := ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L n z hz
    exact ⟨u,hg.symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨diagonalUnit L (Fin n) u,ClassicalBlockDiagonalTorusR7.diagonal_mem_torus L n u,rfl⟩

variable (a : MulAut (GeneralLinearGroup (Fin n) L))
  (C E : GeneralLinearGroup (Fin n) L) (s : (Fin n→Lˣ)→(Fin n→Lˣ))
  (hs : Function.Surjective s)
  (hsquare : ∀u,a (C*diagonalUnit L (Fin n) u*C⁻¹)=E*diagonalUnit L (Fin n) (s u)*E⁻¹)

include hs hsquare in
theorem automorphism_mem (g : GeneralLinearGroup (Fin n) L) :
    a g∈torusConjugate L n E↔g∈torusConjugate L n C := by
  rw [mem_iff_coordinates,mem_iff_coordinates]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := hs v
    exact ⟨u,a.injective (hv.trans (hsquare u).symm)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨s u,hsquare u⟩

include hs hsquare in
theorem projective_mem (x : ProjGenLinGroup (Fin n) L) :
    ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L a x∈
      (torusConjugate L n E).map ProjGenLinGroup.mk↔
    x∈(torusConjugate L n C).map ProjGenLinGroup.mk := by
  constructor
  · rintro ⟨g,hg,hx⟩
    refine ⟨a.symm g,?_,?_⟩
    · apply (automorphism_mem L n a C E s hs hsquare (a.symm g)).mp
      change g∈torusConjugate L n E at hg
      simpa only [MulEquiv.apply_symm_apply] using hg
    · apply (ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) L a).injective
      rw [ProjectiveMatrixFrobeniusR7.automorphismHom_mk,MulEquiv.apply_symm_apply]
      exact hx
  · rintro ⟨g,hg,rfl⟩
    refine ⟨a g,(automorphism_mem L n a C E s hs hsquare g).mpr hg,?_⟩
    exact (ProjectiveMatrixFrobeniusR7.automorphismHom_mk (Fin n) L a g).symm

end Feit.TypeATorusChartMembershipR10
