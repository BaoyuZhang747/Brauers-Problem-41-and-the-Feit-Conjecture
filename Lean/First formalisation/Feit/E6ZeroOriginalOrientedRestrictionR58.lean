import Feit.E6OriginalOrientedSelfTwistR58
import Feit.OrdinaryAbelianQuotientTwistSumR12
import Feit.OrdinaryFiniteCharacterExpansionR6
import Feit.CharacterTransport
import Feit.ExternalTensor

/-! The SAME original oriented Jordan character restricts irreducibly to the
actual simple image. The component calculation removes every nontrivial self
twist; the retained general abelian quotient pairing gives norm one. The second
result uses the literal restricted rho matrices and the actual image equality.
No cover character, restriction irreducibility, norm-one or self-twist premise
is supplied. The original regular-image/canonical/component interpretation is
unchanged, and the prescribed cover character identification remains separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators IsMulCommutative
namespace Feit.E6ZeroOriginalOrientedRestrictionR58
open E6ZeroCyclicLabelsR53

variable {T : Type} [Group T] [Finite T] {U : Type*} [Group U] [Finite U]
  (M : Subgroup T) [M.Normal] [IsMulCommutative (T ⧸ M)]
  (E : Set (Irr T)) (family : Triple 3 → Irr T)
  (hfamily : ∀ i, family i ∈ E) (unipotent : Triple 3 → Irr U)
  (D : E6ZeroOrientedClassicalRestrictionR58.Source M E family hfamily unipotent)
  (hinjective : Function.Injective unipotent)

include D hinjective in
/-- The literal restriction norm for either original oriented label. -/
theorem restriction_norm_one (i : Triple 3)
    (horiented : i = (0,1,2) ∨ i = (0,2,1)) :
    characterInnerProduct ((family i : T → ℂ) ∘ M.subtype)
      ((family i : T → ℂ) ∘ M.subtype) = 1 := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  letI : Fintype (T ⧸ M →* ℂˣ) := Fintype.ofFinite _
  rw [← OrdinaryAbelianQuotientTwistSumR12.sum_quotient_twist_pairing M]
  have hv (ell : T ⧸ M →* ℂˣ) :
      (fun g => (ell (QuotientGroup.mk' M g) : ℂ) * family i g) =
        ((family i).twist (ell.comp (QuotientGroup.mk' M)) : T → ℂ) := by
    funext g
    simp only [Irr.twist_apply, MonoidHom.comp_apply, mul_comm]
  simp_rw [hv, OrdinaryFiniteCharacterExpansionR6.irreducible_pairing]
  rw [Finset.sum_eq_single (1 : T ⧸ M →* ℂˣ)]
  · simp
  · intro ell _ hne
    have hn : (family i).twist (ell.comp (QuotientGroup.mk' M)) ≠ family i := by
      intro hfix
      exact hne (E6OriginalOrientedSelfTwistR58.oriented_self_twist_trivial
        M E family hfamily unipotent D hinjective i horiented ell hfix)
    simp [Ne.symm hn]
  · simp

variable {N : Type*} [Group N] [Finite N]
  (pi : T →* N) (S : Subgroup N) (himage : S = M.map pi)

include D hinjective himage in
/-- Irreducibility of the SAME rho matrices on the actual simple image.
This result is independent of any chosen irreducible cover character. -/
theorem original_restriction_irreducible (i : Triple 3)
    (horiented : i = (0,1,2) ∨ i = (0,2,1))
    (rho : OrdinaryIrreducibleCharacter N)
    (hinflate : ∀ t, family i t = rho.character (pi t)) :
    Representation.IsIrreducible (rho.representation.comp S.subtype) := by
  classical
  let q : M →* S :=
    { toFun := fun m => ⟨pi m, by
        rw [himage]
        exact Subgroup.mem_map.mpr ⟨m, m.property, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        exact pi.map_one
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact pi.map_mul x y }
  have hq : Function.Surjective q := by
    intro s
    have hs : (s : N) ∈ M.map pi := by
      rw [← himage]
      exact s.property
    obtain ⟨t, ht, hpi⟩ := Subgroup.mem_map.mp hs
    refine ⟨⟨t, ht⟩, ?_⟩
    apply Subtype.ext
    exact hpi
  letI : Nonempty (Fin rho.dimension) := ⟨⟨0, rho.degree_pos⟩⟩
  let R : Representation ℂ S (Fin rho.dimension → ℂ) :=
    rho.representation.comp S.subtype
  let RM : Representation ℂ M (Fin rho.dimension → ℂ) := R.comp q
  have hRM : RM.character = (family i : T → ℂ) ∘ M.subtype := by
    funext m
    change rho.character (pi m) = family i m
    exact (hinflate m).symm
  have hnorm : characterInnerProduct RM.character RM.character = 1 := by
    rw [hRM]
    exact restriction_norm_one M E family hfamily unipotent D hinjective i horiented
  have hdim : Module.finrank ℂ (Representation.IntertwiningMap RM RM) = 1 := by
    rw [characterInnerProduct_eq_finrank] at hnorm
    exact_mod_cast hnorm
  have hIrred : Representation.IsIrreducible RM :=
    irreducible_of_finrank_intertwining_self_eq_one RM hdim
  exact (isIrreducible_comp_iff_of_surjective R q hq).mp hIrred

end Feit.E6ZeroOriginalOrientedRestrictionR58
