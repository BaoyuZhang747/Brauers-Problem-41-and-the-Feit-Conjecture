import Feit.B2ConstituentEnumerationR31
import Feit.B2CentralBlockSwapR30

/-! The actual central-block permutation acts on the actual complex
constituents. A transported nonzero constituent map and the already proved
character-projector spectral formula identify the character, not only its
abstract algebra label. The same original representation and comparison are
retained throughout. -/
noncomputable section
open scoped TensorProduct
namespace Feit.B2ConstituentCharacterSwapR31
open Representation B2RationalSplitModelInputR30 B2SimpleGeneratorSwapR30
open B2ConstituentEnumerationR31 B2CentralBlockSwapR30
open RationalHeckeCornerR2 RationalMatrixBaseChangeR2
open MatrixComponentRangeR14 MatrixComponentCharacterProjectorR19
open IsotypicCharacterProjectorR2

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] (rho : Representation ℂ G V)

private theorem character_pullback_of_projector_conjugation
    (eta zeta : Irr G)
    (f : IntertwiningMap eta.realization.representation rho) (hf : f ≠ 0)
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * rho g * T.inv = rho (a g))
    (hproj : T.val * operator zeta.realization.representation rho * T.inv =
      operator eta.realization.representation rho) :
    ∀ g, eta (a g) = zeta g := by
  classical
  let tau := eta.realization.representation
  let sigma := tau.comp a.toMonoidHom
  letI : IsIrreducible tau := eta.realization.irreducible
  letI : IsIrreducible zeta.realization.representation := zeta.realization.irreducible
  letI : IsIrreducible sigma :=
    (isIrreducible_comp_iff_of_surjective tau a.toMonoidHom a.surjective).mpr inferInstance
  have hright (v : V) : T.val (T.inv v) = v :=
    congrArg (fun L : Module.End ℂ V => L v) T.val_inv
  have hinv (g : G) : T.inv * rho (a g) = rho g * T.inv := by
    have hh := congrArg (fun L : Module.End ℂ V => T.inv * L) (hT g)
    simpa only [← mul_assoc, T.inv_val, one_mul] using hh.symm
  let F : IntertwiningMap sigma rho :=
    { toLinearMap := T.inv.comp f.toLinearMap
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro v
        change T.inv (f (tau (a g) v)) = rho g (T.inv (f v))
        rw [IntertwiningMap.isIntertwining tau rho f]
        exact LinearMap.congr_fun (hinv g) (f v) }
  have hF : F ≠ 0 := by
    intro hz
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change f v = 0
    have hv := DFunLike.congr_fun hz v
    change T.inv (f v) = 0 at hv
    have hv' := congrArg (fun w : V => T.val w) hv
    simpa only [hright, map_zero] using hv'
  have hself : operator tau tau = 1 := by
    rw [operator_on_irreducible]
    exact if_pos ⟨Representation.Equiv.refl tau⟩
  have hPf (v) : operator tau rho (f v) = f v := by
    have hh := LinearMap.congr_fun (operator_natural tau tau rho f) v
    rw [hself] at hh
    exact hh
  have hmove : operator zeta.realization.representation rho * T.inv =
      T.inv * operator tau rho := by
    have hh := congrArg (fun L : Module.End ℂ V => T.inv * L) hproj
    simpa only [← mul_assoc, T.inv_val, one_mul] using hh
  have hPF (v) : operator zeta.realization.representation rho (F v) = F v := by
    change operator zeta.realization.representation rho (T.inv (f v)) = T.inv (f v)
    have hh := LinearMap.congr_fun hmove (f v)
    change operator zeta.realization.representation rho (T.inv (f v)) =
      T.inv (operator tau rho (f v)) at hh
    rw [hPf] at hh
    exact hh
  have heq : Nonempty (Representation.Equiv zeta.realization.representation sigma) := by
    by_contra hne
    have hzero : operator zeta.realization.representation sigma = 0 := by
      rw [operator_on_irreducible, if_neg hne]
    apply hF
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hh := LinearMap.congr_fun
      (operator_natural zeta.realization.representation sigma rho F) v
    rw [hzero] at hh
    change operator zeta.realization.representation rho (F v) = F 0 at hh
    rw [hPF, map_zero] at hh
    exact hh
  intro g
  have hh := congrFun (Representation.char_iso heq.some) g
  change zeta.realization.character g = eta.realization.character (a g) at hh
  simpa only [Irr.realization_character] using hh.symm

variable {Q : ℚ} (h : Input Q)
  (alpha : ℂ ⊗[ℚ] Hecke Q ≃ₐ[ℂ] IntertwiningMap rho rho)

theorem central_component_eq (i : Label) :
    component Index rho (decomposition rho h alpha) i 1 =
      alpha (1 ⊗ₜ[ℚ] centralBlock h i) := by
  have hs : splitBaseChange ℂ Index (split h) (1 ⊗ₜ[ℚ] centralBlock h i) =
      Pi.single i (1 : Matrix (Index i) (Index i) ℂ) := by
    funext j
    rw [splitBaseChange_tmul, one_smul]
    change ((split h) ((split h).symm (Pi.single i 1)) j).map (algebraMap ℚ ℂ) = _
    rw [(split h).apply_symm_apply]
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji, Ne.symm hji]
  change alpha ((splitBaseChange ℂ Index (split h)).symm (Pi.single i 1)) = _
  rw [← hs, AlgEquiv.symm_apply_apply]

theorem characters_swap (chars : Label → Irr G)
    (hchars : ∀ i, Nonempty (Representation.Equiv (chars i).realization.representation
      (blockRepresentation rho h alpha i)))
    (hQ : Q ≠ -1) (theta : Hecke Q ≃ₐ[ℚ] Hecke Q)
    (h0 : theta (gen Q 0) = gen Q 1) (h1 : theta (gen Q 1) = gen Q 0)
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * rho g * T.inv = rho (a g))
    (hact : ∀ x, T.val * (alpha (1 ⊗ₜ[ℚ] x)).toLinearMap * T.inv =
      (alpha (1 ⊗ₜ[ℚ] theta x)).toLinearMap) :
    ∀ i g, chars i (a g) = chars (swapLabel i) g := by
  intro i
  obtain ⟨f, hf⟩ := range_occurs rho h alpha i (chars i) (hchars i)
  apply character_pullback_of_projector_conjugation rho (chars i) (chars (swapLabel i))
    f hf a T hT
  have hp (j : Label) : operator (chars j).realization.representation rho =
      (component Index rho (decomposition rho h alpha) j 1).toLinearMap := by
    letI : IsIrreducible (chars j).realization.representation := (chars j).realization.irreducible
    exact character_operator_eq_component Index rho (decomposition rho h alpha)
      coordinate (chars j).realization.representation j (hchars j)
  rw [hp, hp, central_component_eq, central_component_eq, hact,
    centralBlock_swap h hQ theta h0 h1, swapLabel_square]

end Feit.B2ConstituentCharacterSwapR31
