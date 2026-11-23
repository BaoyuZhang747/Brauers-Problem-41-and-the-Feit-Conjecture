import Feit.ModularConstituentImage
import Feit.OrdinaryCharacterAction
import Feit.VirtualFiberProductTransport
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Actual ordinary constituents are one conjugation orbit

The conjugacy of actual simple normal submodules is already proved by modular
Clifford theory.  Here their literal trace functions identify the orbit of
ordinary irreducibles and its stabilizer.  Orbit--stabilizer therefore counts
the actual distinct restriction constituents.  Cyclicity is not needed.
-/

noncomputable section
namespace Feit.OrdinaryCliffordOrbitR3

open Representation ModularConstituentRepresentation ModularConstituentImage

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

abbrev action : MulAction G (Irr N) :=
  OrdinaryCharacterAction.action (MulAut.conjNormal : G →* MulAut N)

local instance : MulAction G (Irr N) := action N

/-- Conjugating a normal constituent preserves the literal restriction pairing. -/
theorem pairing_conjugate (χ : Irr G) (θ : Irr N) (g : G) :
    characterInnerProduct (Irr.automorphism (MulAut.conjNormal g) θ : N → ℂ)
      ((χ : G → ℂ) ∘ N.subtype) =
    characterInnerProduct (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype) := by
  let e : MulAut N := MulAut.conjNormal g
  have hχ : (fun n : N => χ (e.symm n : G)) = (χ : G → ℂ) ∘ N.subtype := by
    funext n
    exact χ.apply_conj (n : G) g⁻¹
  have h := VirtualFiberProduct.pairing_comp_equiv e.symm
    (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype)
  rw [show (fun n => ((χ : G → ℂ) ∘ N.subtype) (e.symm n)) =
    (χ : G → ℂ) ∘ N.subtype from hχ] at h
  rw [show (Irr.automorphism (MulAut.conjNormal g) θ : N → ℂ) =
    (fun n => θ (e.symm n)) from funext (Irr.automorphism_apply _ _)]
  exact h

/-- Two actual occurring irreducibles have genuinely conjugate trace functions. -/
theorem constituents_conjugate (χ : Irr G) (θ ψ : Irr N)
    (hθ : Irr.LiesAbove N.subtype θ χ) (hψ : Irr.LiesAbove N.subtype ψ χ) :
    ∃ g : G, Irr.automorphism (MulAut.conjNormal g) θ = ψ := by
  let R := χ.realization.representation
  let ρ := θ.realization.representation
  let τ := ψ.realization.representation
  let : IsIrreducible R := χ.realization.irreducible
  let : IsIrreducible ρ := θ.realization.irreducible
  let : IsIrreducible τ := ψ.realization.irreducible
  obtain ⟨f, hf⟩ := (Irr.liesAbove_iff_nonzero_intertwiner N.subtype θ χ).mp hθ
  obtain ⟨k, hk⟩ := (Irr.liesAbove_iff_nonzero_intertwiner N.subtype ψ χ).mp hψ
  let S := image N R ρ f
  let T := image N R τ k
  let : IsSimpleModule (MonoidAlgebra ℂ N) S := image_simple N R ρ f hf
  let : IsSimpleModule (MonoidAlgebra ℂ N) T := image_simple N R τ k hk
  obtain ⟨g, ⟨E⟩⟩ := ModularCliffordRestriction.simple_constituents_conjugate N R S T
  let ES := imageEquiv N R ρ f hf
  let ET := (imageEquiv N R τ k hk).trans (equivOfModuleEquiv N R T E)
  let EM := moveEquiv N R S g
  refine ⟨g, ?_⟩
  apply Irr.ext
  intro n
  rw [Irr.automorphism_apply]
  calc
    θ ((MulAut.conjNormal g).symm n) =
        ρ.character ((MulAut.conjNormal g).symm n) :=
      (congrFun θ.realization_character _).symm
    _ = (constituent N R S).character ((MulAut.conjNormal g).symm n) :=
      congrFun (Representation.char_iso ES) _
    _ = (constituent N R (NormalSubmoduleConjugation.conjugate N R g S)).character n := by
      have h := congrFun (Representation.char_iso EM) ((MulAut.conjNormal g).symm n)
      change _ = (constituent N R (NormalSubmoduleConjugation.conjugate N R g S)).character
        (MulAut.conjNormal g ((MulAut.conjNormal g).symm n)) at h
      simpa only [MulEquiv.apply_symm_apply] using h
    _ = τ.character n := (congrFun (Representation.char_iso ET) n).symm
    _ = ψ n := congrFun ψ.realization_character n

/-- The actual restriction packet is exactly the actual conjugation orbit. -/
theorem constituents_eq_orbit (χ : Irr G) (θ : Irr N)
    (hθ : Irr.LiesAbove N.subtype θ χ) :
    {ψ : Irr N | Irr.LiesAbove N.subtype ψ χ} = MulAction.orbit G θ := by
  ext ψ
  constructor
  · intro hψ
    obtain ⟨g, hg⟩ := constituents_conjugate N χ θ ψ hθ hψ
    exact MulAction.mem_orbit_iff.mpr ⟨g, hg⟩
  · intro hψ
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hψ
    change characterInnerProduct (Irr.automorphism (MulAut.conjNormal g) θ : N → ℂ)
      ((χ : G → ℂ) ∘ N.subtype) ≠ 0
    rwa [pairing_conjugate]

/-- Character stabilizers are the actual normal-representation inertia subgroup. -/
theorem stabilizer_eq_inertia (θ : Irr N) :
    MulAction.stabilizer G θ =
      NormalRepresentationInertia.inertia N θ.realization.representation := by
  let : IsIrreducible θ.realization.representation := θ.realization.irreducible
  ext g
  change Irr.automorphism (MulAut.conjNormal g) θ = θ ↔
    Nonempty (Equiv θ.realization.representation
      (NormalRepresentationInertia.conjugate N θ.realization.representation g))
  rw [Irr.automorphism_eq_self_iff]
  constructor
  · intro h
    let : IsIrreducible (NormalRepresentationInertia.conjugate N
        θ.realization.representation g) :=
      (Feit.isIrreducible_comp_iff_of_surjective θ.realization.representation
        (MulAut.conjNormal g).toMonoidHom (MulAut.conjNormal g).surjective).mpr inferInstance
    apply nonempty_representationEquiv_of_character_eq
    funext n
    exact (congrFun θ.realization_character n).trans
      ((h n).symm.trans (congrFun θ.realization_character (MulAut.conjNormal g n)).symm)
  · rintro ⟨E⟩ n
    have h := congrFun (Representation.char_iso E) n
    change θ.realization.character n = θ.realization.character (MulAut.conjNormal g n) at h
    rw [Irr.realization_character] at h
    exact h.symm

/-- Count distinct actual normal constituents by the actual inertia index. -/
theorem constituents_card (χ : Irr G) (θ : Irr N)
    (hθ : Irr.LiesAbove N.subtype θ χ) :
    Nat.card {ψ : Irr N // Irr.LiesAbove N.subtype ψ χ} =
      (NormalRepresentationInertia.inertia N θ.realization.representation).index := by
  have he : {ψ : Irr N // Irr.LiesAbove N.subtype ψ χ} ≃ MulAction.orbit G θ :=
    Equiv.setCongr (constituents_eq_orbit N χ θ hθ)
  rw [Nat.card_congr he,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G θ),
    stabilizer_eq_inertia N θ]
  rfl

end Feit.OrdinaryCliffordOrbitR3
