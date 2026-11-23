import Feit.CyclicIrreducibleExtension
import Feit.VirtualMultiplicityLine

/-!
# The genuine quotient line between two extensions

For arbitrary finite quotient, two ordinary representations with equal
irreducible normal restrictions differ by a unique quotient linear character.
The line is the determinant of the actual one-dimensional normal Hom action.
No cyclicity or supplied extension parametrization is used here.
-/

noncomputable section
namespace Feit.CyclicExtensionDifference

variable {A V W : Type*} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (N : Subgroup A) [N.Normal]
  (R : Representation ℂ A V) (S : Representation ℂ A W)
  [Representation.IsIrreducible (R.comp N.subtype)]

/-- The actual determinant line of the normal intertwiner representation. -/
def line : A ⧸ N →* ℂˣ :=
  VirtualMultiplicity.determinantLine (VirtualMultiplicity.representation N R S)

theorem hom_action_scalar
    (hchar : Representation.character (R.comp N.subtype) =
      Representation.character (S.comp N.subtype))
    (g : A) (f : VirtualMultiplicity.Space N R S) (v : V) :
    S g (f (R g⁻¹ v)) = (line N R S (QuotientGroup.mk' N g) : ℂ) • f v := by
  have hdim := finrank_intertwining_eq_one_of_character_eq
    (R.comp N.subtype) (S.comp N.subtype) hchar
  have he := VirtualMultiplicity.eq_determinantLine_smul
    (VirtualMultiplicity.representation N R S) hdim (QuotientGroup.mk' N g)
  have h := congrArg (fun T : Module.End ℂ (VirtualMultiplicity.Space N R S) => T f v) he
  simpa only [line, VirtualMultiplicity.representation_mk, LinearMap.smul_apply,
    Module.End.one_apply, Representation.IntertwiningMap.coe_smul, Pi.smul_apply] using h

theorem nonempty_twist_equiv
    (hchar : Representation.character (R.comp N.subtype) =
      Representation.character (S.comp N.subtype)) :
    Nonempty (Representation.Equiv
      (WreathTensor.scalarTwist ((line N R S).comp (QuotientGroup.mk' N)) R) S) := by
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    (R.comp N.subtype) (S.comp N.subtype) hchar
  refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun g => ?_)⟩
  apply LinearMap.ext
  intro v
  have h := hom_action_scalar N R S hchar g e.toIntertwiningMap (R g v)
  rw [R.inv_self_apply] at h
  change e.toLinearEquiv ((line N R S (QuotientGroup.mk' N g) : ℂ) • R g v) =
    S g (e.toLinearEquiv v)
  rw [map_smul]
  exact h.symm

/-- The quotient line gives the literal trace identity on the original group. -/
theorem character_eq_line_mul
    (hchar : Representation.character (R.comp N.subtype) =
      Representation.character (S.comp N.subtype)) (g : A) :
    S.character g = (line N R S (QuotientGroup.mk' N g) : ℂ) * R.character g := by
  obtain ⟨e⟩ := nonempty_twist_equiv N R S hchar
  have he := congrFun (Representation.char_iso e) g
  change LinearMap.trace ℂ V
    ((line N R S (QuotientGroup.mk' N g) : ℂ) • R g) = _ at he
  simpa only [map_smul, smul_eq_mul, Representation.character] using he.symm

/-- Any quotient line producing this trace identity is the same actual line. -/
theorem line_unique
    (hchar : Representation.character (R.comp N.subtype) =
      Representation.character (S.comp N.subtype))
    (ℓ : A ⧸ N →* ℂˣ)
    (hℓ : ∀ g : A, S.character g = (ℓ (QuotientGroup.mk' N g) : ℂ) * R.character g) :
    ℓ = line N R S := by
  letI : Representation.IsIrreducible R := CyclicIrreducibleExtension.irreducible_of_restriction N R
  let T := WreathTensor.scalarTwist (ℓ.comp (QuotientGroup.mk' N)) R
  letI : Representation.IsIrreducible T := (scalarTwist_irreducible_iff _ R).mpr inferInstance
  have hT : T.character = S.character := by
    funext g
    change LinearMap.trace ℂ V ((ℓ (QuotientGroup.mk' N g) : ℂ) • R g) = _
    rw [map_smul, smul_eq_mul]
    exact (hℓ g).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left T S hT
  let f : VirtualMultiplicity.Space N R S :=
    ⟨e.toLinearEquiv.toLinearMap, fun n => by
      have he := e.toIntertwiningMap.isIntertwining' (n : A)
      have hn : QuotientGroup.mk' N (n : A) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      change e.toLinearEquiv.toLinearMap.comp (R (n : A)) =
        (S (n : A)).comp e.toLinearEquiv.toLinearMap
      change e.toLinearEquiv.toLinearMap.comp
        ((ℓ (QuotientGroup.mk' N (n : A)) : ℂ) • R (n : A)) = _ at he
      simpa only [hn, map_one, Units.val_one, one_smul] using he⟩
  have hf : f ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have he := congrArg (fun z : VirtualMultiplicity.Space N R S => z v) hz
    change e.toLinearEquiv v = 0 at he
    apply hv
    apply e.toLinearEquiv.injective
    simpa only [map_zero] using he
  apply MonoidHom.ext
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  apply Units.ext
  apply smul_left_injective ℂ hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have he := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) (R g⁻¹ v)
  change e.toLinearEquiv ((ℓ (QuotientGroup.mk' N g) : ℂ) • R g (R g⁻¹ v)) =
    S g (e.toLinearEquiv (R g⁻¹ v)) at he
  rw [R.self_inv_apply, map_smul] at he
  exact he.trans (hom_action_scalar N R S hchar g f v)

end Feit.CyclicExtensionDifference
