import Feit.SplitDOriginalGraphFactorR38

/-! Transport the same graph extension to the literal quotient preimage.
The graph character may be quadratic or cubic over Q. Only its given field
bound is used; the existing private product geometry is reused verbatim. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6GraphPreimageTransportR38
open CharacterExtensions

variable {S F Gamma A : Type*} [Group S] [Finite S]
  [Group F] [Finite F] [Group Gamma] [Finite Gamma] [Group A] [Finite A]
  (rho : F × Gamma →* MulAut S) (E : S ⋊[rho] (F × Gamma) ≃* A)

local notation "G" => MonoidHom.prod (1 : Gamma →* F) (MonoidHom.id Gamma)
local notation "rhoG" => rho.comp G
local notation "q" => SemidirectProduct.rightHom.comp E.symm.toMonoidHom
local notation "N" => MonoidHom.ker q
local notation "e0" => QuotientGroup.quotientKerEquivOfSurjective q
  (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
local notation "i2" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0)) G
local notation "E2" => MonoidHom.range i2
local notation "B2" => quotientPreimage N E2

/-- The literal graph preimage carries the same given extension and field. -/
theorem exists_same_graph_extension
    (chi : Irr S) (theta : Irr N)
    (htheta : ∀ n : N, theta n = chi (E.symm (n : A)).left)
    (K : IntermediateField ℚ ℂ)
    (Z : Irr (S ⋊[rhoG] Gamma)) (hZfield : Z.field ≤ K)
    (hZ : ∀ s : S, Z (SemidirectProduct.inl s) = chi s) :
    ∃ eG : S ⋊[rhoG] Gamma ≃* B2,
      (∀ s, (eG s : A) = E ⟨s.left, (1, s.right)⟩) ∧
      ∃ Y2 : OnPreimage N theta E2,
        (∀ b : B2, Y2 b = Z (eG.symm b)) ∧
        Y2.val.field = Z.field ∧ Y2.val.field ≤ K := by
  classical
  have hpreimage : ∃ eG : S ⋊[rhoG] Gamma ≃* B2,
      ∀ s, (eG s : A) = E ⟨s.left, (1, s.right)⟩ :=
    by
      run_tac
        let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38
          `Feit.SplitDOriginalGraphFactorR38.original_graph_preimage
        unless declaration ==
            "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.original_graph_preimage".toName do
          throwError "Unexpected retained original_graph_preimage private identifier"
        unless (← Lean.getEnv).contains declaration do
          throwError "Retained original_graph_preimage declaration is unavailable"
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          exact $(Lean.mkIdent declaration) $(Lean.mkIdent `rho) $(Lean.mkIdent `E)))
  obtain ⟨eG, hEG⟩ := hpreimage
  have hcoords (b : B2) : E.symm (b : A) =
      ⟨(eG.symm b).left, (1, (eG.symm b).right)⟩ := by
    have hh := congrArg E.symm (hEG (eG.symm b))
    simpa only [eG.apply_symm_apply, E.symm_apply_apply] using hh
  let Yval : Irr B2 :=
    Irr.ofOrdinary (Z.realization.pullback eG.symm.toMonoidHom eG.symm.surjective)
  have hnormal (n : (N).subgroupOf B2) :
      Yval (n : B2) = normalCharacter N theta B2 (le_quotientPreimage N E2) n := by
    rw [normalCharacter_apply, htheta]
    change Z.realization.character (eG.symm (n : B2)) =
      chi (E.symm ((n : B2) : A)).left
    rw [Z.realization_character]
    have hn : q ((n : B2) : A) = 1 := n.property
    have hr : (eG.symm (n : B2)).right = 1 :=
      (congrArg (fun z => z.right.2) (hcoords (n : B2))).symm.trans
        (congrArg Prod.snd hn)
    have he : eG.symm (n : B2) =
        SemidirectProduct.inl (E.symm ((n : B2) : A)).left := by
      apply SemidirectProduct.ext
      · exact (congrArg SemidirectProduct.left (hcoords (n : B2))).symm
      · exact hr
    rw [he]
    exact hZ _
  let Y2 : OnPreimage N theta E2 := ⟨Yval, hnormal⟩
  have hY (b : B2) : Y2 b = Z (eG.symm b) := by
    change Z.realization.character (eG.symm b) = Z (eG.symm b)
    exact congrFun Z.realization_character (eG.symm b)
  have hYfield : Y2.val.field = Z.field := by
    change characterField (Yval : B2 → ℂ) = Z.field
    have hv : (Yval : B2 → ℂ) = (Z : S ⋊[rhoG] Gamma → ℂ) ∘ eG.symm := funext hY
    exact (congrArg characterField hv).trans
      (characterField_comp_eq_of_surjective (Z : S ⋊[rhoG] Gamma → ℂ) eG.symm eG.symm.surjective)
  exact ⟨eG, hEG, Y2, hY, hYfield, hYfield.le.trans hZfield⟩

end Feit.E6GraphPreimageTransportR38
