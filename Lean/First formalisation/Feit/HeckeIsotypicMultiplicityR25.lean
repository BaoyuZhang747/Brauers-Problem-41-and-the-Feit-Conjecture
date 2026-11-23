import Feit.HeckeIsotypicSimpleCornerR25
import Feit.HeckeOriginalSelectedConstituentR24
import Feit.HeckeCornerPrimitiveExistenceR24

/-! The multiplicity of a literal constituent is the actual normal Hom
dimension used by the original whole-component evaluation. Every occurrence
factors through its canonical character projector. The same selected
normal equivalence transports the domain; no multiplicity equality or
support hypothesis survives in the occurrence constructor. -/

noncomputable section
namespace Feit.HeckeIsotypicMultiplicityR25
open Representation PrimitiveIdempotentR2 HeckeLocalCornerCorrectionR18
open IsotypicCharacterProjectorR2

variable {G V U H : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [Ring H] [Algebra ℂ H]
  (rho : Representation ℂ G V) (Phi : H ≃ₐ[ℂ] IntertwiningMap rho rho)
  (tau : Representation ℂ G U) [IsIrreducible tau]
  (e : H) (hprojector : Phi e = intertwiner tau rho)

include hprojector in
/-- The projector equality, produced by the preceding occurrence theorem,
fixes every map from the same normal constituent. -/
theorem occurrence_supported (f : IntertwiningMap tau rho) (x : U) :
    Phi e (f x) = f x := by
  classical
  rw [hprojector]
  have h := operator_natural tau tau rho f
  have ht : operator tau tau = 1 := by
    rw [operator_on_irreducible, if_pos ⟨Representation.Equiv.refl tau⟩]
  rw [ht] at h
  exact LinearMap.congr_fun h x

/-- Factor the actual occurrence through the same canonical component. -/
def intoComponent (f : IntertwiningMap tau rho) :
    IntertwiningMap tau (localRepresentation rho Phi e) where
  toLinearMap := f.toLinearMap.codRestrict
    (IntertwiningMap.range rho rho (Phi e)).toSubmodule
    (fun x => ⟨f x, occurrence_supported rho Phi tau e hprojector f x⟩)
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (f.isIntertwining' g) x

variable (he : IsIdempotentElem e) (pi : he.Corner)
local notation "S" => localRepresentation rho Phi e
local notation "P" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (Phi (Subtype.val pi)))
local notation "M" => IntertwiningMap (P) (S)

/-- This is the SAME normal Hom space used by the whole-component evaluation.
Its domain changes through the prescribed t, with no new equivalence choice. -/
def occurrenceHomEquiv (t : Representation.Equiv tau (P)) :
    IntertwiningMap tau rho ≃ₗ[ℂ] (M) := by
  let inc : IntertwiningMap (S) rho :=
    { toLinearMap := (IntertwiningMap.range rho rho (Phi e)).toSubmodule.subtype
      isIntertwining' g := by apply LinearMap.ext; intro x; rfl }
  exact
    { toFun := fun f => (intoComponent rho Phi tau e hprojector f).comp t.symm.toIntertwiningMap
      invFun := fun f => (inc.comp f).comp t.toIntertwiningMap
      left_inv := fun f => by
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        change f (t.symm (t x)) = f x
        exact congrArg f (t.symm_apply_apply x)
      right_inv := fun f => by
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (f (t (t.symm x)) : V) = (f x : V)
        exact congrArg (fun y => (f y : V)) (t.apply_symm_apply x)
      map_add' := fun f g => by
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        rfl
      map_smul' := fun c f => by
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        rfl }

include hprojector in
/-- The manuscript character pairing is exactly this Hom multiplicity. -/
theorem pairing_eq_multiplicity (t : Representation.Equiv tau (P)) :
    Feit.characterInnerProduct tau.character rho.character =
      (Module.finrank ℂ (M) : ℂ) := by
  rw [Feit.characterInnerProduct_eq_finrank]
  exact congrArg (fun n : ℕ => (n : ℂ))
    (occurrenceHomEquiv rho Phi tau e hprojector he pi t).finrank_eq

/-- A literal occurrence constructs the canonical simple component, a primitive
and its normal equivalence before any response, with the actual multiplicity.
Neither a component, a support law nor a decomposition is an input. -/
theorem exists_isotypic_multiplicity
    (hocc : Feit.characterInnerProduct tau.character rho.character ≠ 0) :
    ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧ Phi e = intertwiner tau rho ∧
      ∃ pi : he.Corner, IsPrimitive pi ∧
        ∃ f : IntertwiningMap tau rho, f ≠ 0 ∧
          ∃ a : he.Corner,
            ∃ t : Representation.Equiv tau (Phi pi.val).range.toRepresentation,
              (∀ x, (t x : V) = Phi pi.val (Phi a.val (f x))) ∧
              Feit.characterInnerProduct tau.character rho.character =
                (Module.finrank ℂ (IntertwiningMap
                  (Phi pi.val).range.toRepresentation (localRepresentation rho Phi e)) : ℂ) := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨e, he, hs, hprojector, ⟨f, hf⟩, hsupport⟩ :=
    HeckeIsotypicSimpleCornerR25.exists_simple_corner_of_pairing rho Phi tau hocc
  letI : IsSimpleRing he.Corner := hs
  obtain ⟨pi, hpi⟩ := HeckeCornerPrimitiveExistenceR24.exists_corner_primitive
    (K := ℂ) rho Phi e he
  obtain ⟨a, t, ht⟩ := HeckeOriginalSelectedConstituentR24.exists_equiv_selected_primitive
    rho Phi e he pi hpi tau f hf (hsupport f)
  exact ⟨e, he, hs, hprojector, pi, hpi, f, hf, a, t, ht,
    pairing_eq_multiplicity rho Phi tau e hprojector he pi t⟩

end Feit.HeckeIsotypicMultiplicityR25
