import Feit.FiniteInductionPairingR3
import Feit.StandardLinearInductionR3
import Feit.CenteredLinearEmbeddedPairR3

/-! The common-GL induced-family pairing is exactly the restriction pairing
on the selector's original SL subgroup and original Heisenberg character.
The ambient representation is actual, with no irreducibility requirement.
An irreducible SL character may be substituted only by its literal restriction
equality. No multiplicity-one or unipotent-character identification is an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardLinearRestrictionPairingR3
open CenteredJordanSumR2

variable (K : Type) [Field K] [Finite K]
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (n : ℕ) (hsize : ∑ s, lengths s = n)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def specialInclusion : Matrix.SpecialLinearGroup (Index lengths) K →*
    StandardLinearInductionR3.generalLinear K n :=
  (StandardLinearInductionR3.ambientEquiv K lengths n hsize).toMonoidHom.comp
    Matrix.SpecialLinearGroup.toGL

omit [Finite K] in
theorem specialInclusion_upper (u : CenteredUnipotentHeisenbergR2.upper K lengths) :
    specialInclusion K lengths n hsize (CenteredLinearEmbeddedPairR3.inclusion K lengths u) =
      StandardLinearInductionR3.inclusion K lengths n hsize u := by
  simp only [specialInclusion, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    CenteredLinearEmbeddedPairR3.toGL_inclusion, StandardLinearInductionR3.inclusion]
  rfl

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem restriction_pairing
    (ρ : Representation ℂ (StandardLinearInductionR3.generalLinear K n) W) :
    characterInnerProduct (StandardLinearInductionR3.induced K lengths n hsize p) ρ.character =
      characterInnerProduct (CenteredLinearEmbeddedPairR3.embeddedEta K lengths p)
        (fun u => Representation.character (ρ.comp (specialInclusion K lengths n hsize)) u.val) := by
  rw [StandardLinearInductionR3.induced, FiniteInductionPairingR3.induced_irr]
  have h₁ := VirtualFiberProduct.pairing_comp_equiv
    (StandardLinearInductionR3.upperEquiv K lengths n hsize)
    (StandardLinearInductionR3.inducingEta K lengths n hsize p)
    (fun u => ρ.character u.val)
  have h₂ := VirtualFiberProduct.pairing_comp_equiv
    (CenteredLinearEmbeddedPairR3.upperEquiv K lengths)
    (CenteredLinearEmbeddedPairR3.embeddedEta K lengths p)
    (fun u => Representation.character (ρ.comp (specialInclusion K lengths n hsize)) u.val)
  rw [← h₁, ← h₂]
  congr 1
  · funext u
    rw [StandardLinearInductionR3.inducingEta_original,
      CenteredLinearEmbeddedPairR3.embeddedEta_original]
  · funext u
    change ρ.character (StandardLinearInductionR3.inclusion K lengths n hsize u) =
      ρ.character (specialInclusion K lengths n hsize
        (CenteredLinearEmbeddedPairR3.inclusion K lengths u))
    rw [specialInclusion_upper]

theorem restriction_pairing_irr
    (ρ : Irr (StandardLinearInductionR3.generalLinear K n))
    (χ : Irr (Matrix.SpecialLinearGroup (Index lengths) K))
    (hχ : ∀ g, χ g = ρ (specialInclusion K lengths n hsize g)) :
    characterInnerProduct (StandardLinearInductionR3.induced K lengths n hsize p) ρ =
      characterInnerProduct (CenteredLinearEmbeddedPairR3.embeddedEta K lengths p)
        ((χ : Matrix.SpecialLinearGroup (Index lengths) K → ℂ) ∘
          (CenteredLinearEmbeddedPairR3.embeddedUpper K lengths).subtype) := by
  have h := restriction_pairing K lengths n hsize p ρ.realization.representation
  have hρ : ρ.realization.representation.character = (ρ : _ → ℂ) := ρ.realization_character
  have hc (g : Matrix.SpecialLinearGroup (Index lengths) K) :
      Representation.character (ρ.realization.representation.comp
        (specialInclusion K lengths n hsize)) g =
          ρ (specialInclusion K lengths n hsize g) :=
    congrFun ρ.realization_character (specialInclusion K lengths n hsize g)
  rw [hρ] at h
  rw [h]
  congr 1
  funext u
  exact (hc u.val).trans (hχ u.val).symm

end Feit.StandardLinearRestrictionPairingR3
