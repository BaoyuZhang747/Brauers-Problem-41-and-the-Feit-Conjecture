import Feit.ConductorWidthLocalVectors
import Feit.ConductorWidthSpace
import Feit.ConductorWidthActionOrbit

/-! # Every binary hyperplane occurs as an original value stabilizer

The sign character of a hyperplane is extended to the original character-field
Galois group, and the proved Fourier theorem chooses an original value.
The actual orbit condition forces its stabilizer to equal that hyperplane.
-/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

theorem exists_value_stabilizer_eq_hyperplane
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (horbit : ∀ g : G, Nat.card (MulAction.orbit (spaceSubgroup U)
      (ConductorWidthGalois.value χ g)) ≤ 2)
    (H : Submodule (ZMod 2) U)
    (hH : Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) U) :
    letI := galoisAddAction (spaceInclusion U)
    ∃ g : G, Code.pointStabilizer (V := U) (ConductorWidthGalois.value χ g) = H := by
  letI := galoisAddAction (spaceInclusion U)
  have hproper : H < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    rw [htop, finrank_top] at hH
    omega
  obtain ⟨f, hf, hle⟩ := H.exists_le_ker_of_lt_top hproper
  have hdimf := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hker : f.ker = H := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hle
    omega
  obtain ⟨η, hη⟩ := exists_complex_character_of_binary_form U f
  obtain ⟨g, hg⟩ := exists_value_stabilizer_le_kernel χ η
  have hKH : Code.pointStabilizer (V := U) (ConductorWidthGalois.value χ g) ≤ H := by
    intro v hv
    rw [← hker]
    change f v = 0
    apply (binarySign_eq_one_iff (f v)).mp
    rw [← hη v]
    apply hg (v.val.toMul : χ.field ≃ₐ[ℚ] χ.field)
    exact (Code.mem_pointStabilizer (ConductorWidthGalois.value χ g) v).mp hv
  have hsmall : Nat.card (AddAction.orbit U (ConductorWidthGalois.value χ g)) ≤ 2 := by
    have heq := galois_orbit_eq_range_orbit (spaceInclusion U)
      (ConductorWidthGalois.value χ g)
    exact (congrArg (fun s : Set χ.field => Nat.card s) heq).trans_le (horbit g)
  have hdimK := (Code.orbit_card_le_two_iff (ConductorWidthGalois.value χ g)).mp hsmall
  change Module.finrank Code.F₂ H + 1 = Module.finrank Code.F₂ U at hH
  refine ⟨g, Submodule.eq_of_le_of_finrank_le hKH ?_⟩
  omega

theorem identity_value_stabilizer_eq_top
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ)) :
    letI := galoisAddAction (spaceInclusion U)
    Code.pointStabilizer (V := U) (ConductorWidthGalois.value χ 1) = ⊤ := by
  letI := galoisAddAction (spaceInclusion U)
  have hvalue : ConductorWidthGalois.value χ 1 = (χ.degree : χ.field) := by
    apply Subtype.ext
    exact χ.character_one
  apply top_unique
  intro v _
  change spaceInclusion U (Multiplicative.ofAdd v)
    (ConductorWidthGalois.value χ 1) = ConductorWidthGalois.value χ 1
  rw [hvalue]
  exact map_natCast _ _

end Feit.ConductorWidthTrace
