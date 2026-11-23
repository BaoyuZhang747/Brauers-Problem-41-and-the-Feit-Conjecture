import Feit.OddDualityTheorem
import Feit.QuotientCharacterCommonReturnR11
import Feit.CyclotomicMatchedConstructor
import Feit.CharacterTransport
import Feit.MackeyConsequences

/-! The same real upper and lower on an odd prescribed actor subgroup.
The two real extensions and their Brauer models are chosen once. Exact
field preservation gives the trivial common quotient return on those
models. The lower character is on the literal intersection. -/

noncomputable section
namespace Feit.E8RealOddOriginalOddMatchedR50

variable {A : Type*} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (theta : OrdinaryIrreducibleCharacter N)
  (lambda : OrdinaryIrreducibleCharacter (N.subgroupOf H))
  (geo : MatchedPairGeometry N H)
  (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
  [IsCyclic (A ⧸ N)] [IsCyclic (H ⧸ N.subgroupOf H)]
  (hoddA : Odd (Nat.card (A ⧸ N)))
  (hoddH : Odd (Nat.card (H ⧸ N.subgroupOf H)))
  (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
  (hinvTheta : ∀ a : A, ∀ n : N,
    theta.character (conjugationAction N a n) = theta.character n)
  (hinvLambda : ∀ h : H, ∀ n : N.subgroupOf H,
    lambda.character (conjugationAction (N.subgroupOf H) h n) = lambda.character n)
  (hrealTheta : ∀ n, star (theta.character n) = theta.character n)
  (hrealLambda : ∀ n, star (lambda.character n) = lambda.character n)
  (hfield : lambda.field = theta.field)

include geo hcentral hoddA hoddH hA hH hinvTheta hinvLambda
  hrealTheta hrealLambda hfield in
/-- The invariance, reality and common field are preceding native outputs.
Only cyclic odd quotient data are used; the ambient extension may be nonsplit. -/
theorem original_odd_matched :
    ∃ P : CyclotomicMatchedPairData N H theta (conjugationImage N),
      (∀ m : (N ⊓ H : Subgroup A), P.alpha.character m =
        lambda.character ((MackeyConsequences.intersectionEquiv N H).symm m)) ∧
      P.alpha.field = theta.field := by
  obtain ⟨X, _, hXfield, _⟩ := CharacterExtensions.unique_real_extension
    N (Irr.ofOrdinary theta) hoddA hA hinvTheta hrealTheta
  obtain ⟨Y, _, hYfield, _⟩ := CharacterExtensions.unique_real_extension
    (N.subgroupOf H) (Irr.ofOrdinary lambda) hoddH hH hinvLambda hrealLambda
  let e := MackeyConsequences.intersectionEquiv N H
  let alpha := lambda.pullbackOfEquiv e.symm
  have halpha : alpha.field = lambda.field := lambda.pullback_field _ _
  have hXfield' : X.val.field = theta.field := by
    simpa only [Irr.field_ofOrdinary] using hXfield
  have hYfield' : Y.val.field = lambda.field := by
    simpa only [Irr.field_ofOrdinary] using hYfield
  let R := (hA.realise X.val.realization).representation
  let S := (hH.realise Y.val.realization).representation
  have hR : ∀ n : N, (R.character (n : A) : ℂ) = theta.character n := by
    intro n
    exact ((hA.realise X.val.realization).affords _).trans
      ((congrFun X.val.realization_character _).trans (X.property n))
  have hS : ∀ m : (N ⊓ H : Subgroup A),
      (S.character ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m := by
    intro m
    exact ((hH.realise Y.val.realization).affords _).trans
      ((congrFun Y.val.realization_character _).trans (Y.property (e.symm m)))
  have hc (d : Subgroup.centralizer (N : Set A)) : d.val = 1 :=
    Subgroup.mem_bot.mp (hcentral ▸ d.property)
  let P : CyclotomicMatchedPairData N H theta (conjugationImage N) :=
    cyclotomicMatchedPairOfRepresentations N H theta alpha geo R S hR hS
      (1 : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ)
      (by intro d v; rw [hc d, map_one]; simp)
      (by
        intro d v
        have hd : (⟨d.val, geo.centralizer_le d.property⟩ : H) = 1 :=
          Subtype.ext (hc d)
        rw [hd, map_one]
        simp)
      (by
        intro sigma hfix
        have hfixLambda : FixesFieldInCyclotomicClosure lambda.field sigma := by
          rwa [halpha] at hfix
        have hfixTheta : FixesFieldInCyclotomicClosure theta.field sigma := by
          rwa [hfield] at hfixLambda
        have hX : Irr.galoisConjugate hA sigma X.val = X.val :=
          (Irr.galoisConjugate_eq_self_iff hA sigma X.val).mpr
            (by rwa [hXfield'])
        have hY : Irr.galoisConjugate hH sigma Y.val = Y.val :=
          (Irr.galoisConjugate_eq_self_iff hH sigma Y.val).mpr
            (by rwa [hYfield'])
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          N H X.val Y.val hA hH sigma 1
          (by simpa only [MonoidHom.one_comp, Irr.twist_one] using hX)
          (by simpa only [MonoidHom.one_comp, Irr.twist_one] using hY)
        exact ⟨Q⟩)
  exact ⟨P, fun _ => rfl, halpha.trans hfield⟩

set_option pp.maxSteps 20000 in
#check original_odd_matched

end Feit.E8RealOddOriginalOddMatchedR50
