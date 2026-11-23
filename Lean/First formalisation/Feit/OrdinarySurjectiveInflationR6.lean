import Feit.OrdinaryCharacterAction
import Feit.LadischConstituents
import Feit.OrdinaryCliffordOrbitR3

/-! Literal inflation of actual irreducible characters along a surjection.
The restriction occurrence transport uses a commuting square of surjections,
not a supplied character correspondence or Harish--Chandra coefficient. -/

noncomputable section
namespace Feit.OrdinarySurjectiveInflationR6

variable {P L : Type} [Group P] [Group L]
  (f : P →* L) (hf : Function.Surjective f)

def inflate (rho : Irr L) : Irr P :=
  Irr.ofOrdinary (rho.realization.pullback f hf)

@[simp] theorem inflate_apply (rho : Irr L) (p : P) :
    inflate f hf rho p = rho (f p) :=
  congrFun rho.realization_character (f p)

theorem inflate_injective : Function.Injective (inflate f hf) := by
  intro rho psi he
  apply Irr.ext
  intro l
  obtain ⟨p, rfl⟩ := hf l
  exact (inflate_apply f hf rho p).symm.trans
    ((congrArg (fun chi : Irr P => chi p) he).trans (inflate_apply f hf psi p))

@[simp] theorem inflate_field (rho : Irr L) :
    (inflate f hf rho).field = rho.field := by
  change characterField (inflate f hf rho : P → ℂ) = characterField (rho : L → ℂ)
  rw [show (inflate f hf rho : P → ℂ) = (rho : L → ℂ) ∘ f from
    funext (inflate_apply f hf rho)]
  exact characterField_comp_eq_of_surjective _ _ hf

variable [Finite P] [Finite L] (C : Subgroup P) (D : Subgroup L)
  (fC : C →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : C, (fC c : L) = f (c : P))

include hsquare in
theorem liesAbove_iff (rho : Irr L) (theta : Irr D) :
    Irr.LiesAbove C.subtype (inflate fC hfC theta) (inflate f hf rho) ↔
      Irr.LiesAbove D.subtype theta rho := by
  change characterInnerProduct (inflate fC hfC theta : C → ℂ)
    ((inflate f hf rho : P → ℂ) ∘ C.subtype) ≠ 0 ↔
      characterInnerProduct (theta : D → ℂ) ((rho : L → ℂ) ∘ D.subtype) ≠ 0
  rw [show (inflate fC hfC theta : C → ℂ) = (theta : D → ℂ) ∘ fC from
    funext (inflate_apply fC hfC theta)]
  rw [show ((inflate f hf rho : P → ℂ) ∘ C.subtype) =
      ((rho : L → ℂ) ∘ D.subtype) ∘ fC from funext (fun c => by
        simp only [Function.comp_apply, inflate_apply]
        exact congrArg rho (hsquare c).symm)]
  have he := nonzero_intertwiner_comp_iff_of_surjective theta.realization.representation
    (rho.realization.representation.comp D.subtype) fC hfC
  rw [← characterInnerProduct_ne_zero_iff_nonzero_intertwiner,
    ← characterInnerProduct_ne_zero_iff_nonzero_intertwiner] at he
  change characterInnerProduct (theta.realization.character ∘ fC)
    ((rho.realization.character ∘ D.subtype) ∘ fC) ≠ 0 ↔
      characterInnerProduct theta.realization.character
        (rho.realization.character ∘ D.subtype) ≠ 0 at he
  simpa only [Irr.realization_character] using he

variable [C.Normal] [D.Normal]

include hsquare in
theorem inflate_conjugate (p : P) (theta : Irr D) :
    inflate fC hfC (Irr.automorphism (MulAut.conjNormal (f p)) theta) =
      Irr.automorphism (MulAut.conjNormal p) (inflate fC hfC theta) := by
  apply Irr.ext
  intro c
  have he : fC ((MulAut.conjNormal p).symm c) =
      (MulAut.conjNormal (f p)).symm (fC c) := by
    apply Subtype.ext
    rw [hsquare]
    rw [MulAut.conjNormal_symm_apply, MulAut.conjNormal_symm_apply]
    rw [hsquare]
    simp only [map_mul, map_inv]
  simp only [inflate_apply, Irr.automorphism_apply, he]

end Feit.OrdinarySurjectiveInflationR6
