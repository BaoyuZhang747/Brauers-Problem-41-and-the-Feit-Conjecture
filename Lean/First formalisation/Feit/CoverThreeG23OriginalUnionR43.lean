import Feit.CoverThreeG23BorelR35

/-!
The two exhaustive degree cases for a faithful character of 3.G2(3),
using the already checked original centre and original Borel constructions.
The input is the precise ATLAS field table, the original outer inversion
and the same 13:6 Borel character values. The full stabilizer, the lower
character and its field remain native deductions.

The Gaussian period uses the retained prescribed positive square root,
not an arbitrary primitive thirteenth root. This is exactly the accepted
original Borel/period specialization. Nonfaithful characters and other
exceptional covers are outside this theorem.
-/
noncomputable section
set_option Elab.async false
namespace Feit.CoverThreeG23OriginalUnionR43

/-- Raw original Borel and Gaussian-period data. The centre embedding is
the actual multiplication copy; no lower matched character is supplied. -/
structure BorelInput (G : Type*) [Group G] where
  B : Type
  [groupB : Group B]
  [finiteB : Finite B]
  H : Subgroup G
  centre_le : Subgroup.center G ≤ H
  product : H ≃* Subgroup.center G × B
  centre_value : ∀ z : Subgroup.center G, product ⟨z, centre_le z.property⟩ = (z, 1)
  orderB : Nat.card B = 78
  mu : OrdinaryIrreducibleCharacter B
  period : ℂ
  degree_value : mu.character 1 = 6
  period_value : 2 * period + 1 = (Real.sqrt 13 : ℂ)
  values : ∀ b, mu.character b = 6 ∨ mu.character b = 0 ∨
    mu.character b = period ∨ mu.character b = -1 - period
  attained : ∃ b, mu.character b = period

attribute [instance] BorelInput.groupB BorelInput.finiteB

/-- Every original faithful character is handled by the exact degree
split, retaining the same full automorphism stabilizer and lower field. -/
theorem original_faithful_relation {G : Type} [Group G] [Finite G]
    [IsCyclic (Subgroup.center G)]
    (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.representation)
    (hcardZ : Nat.card (Subgroup.center G) = 3)
    (hcardG : Nat.card G = 12737088)
    (hinvert : ∀ a : MulAut G, a ∉ innerAutomorphisms G →
      ∀ z : Subgroup.center G, a (z : G) = (z : G)⁻¹)
    (htable : rho.field = if rho.degree = 189 then
      cyclotomicField 3 ⊔ IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}
      else cyclotomicField 3)
    (D : BorelInput G)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    ∃ P : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
      P.ambient = G ∧
      P.pair.alpha.degree = (if rho.degree = 189 then 6 else 1) ∧
      P.pair.alpha.field = rho.field ∧
      (rho.degree = 189 → HEq P.lower D.H) ∧
      (rho.degree ≠ 189 → HEq P.lower (Subgroup.center G)) := by
  classical
  by_cases hd : rho.degree = 189
  · have ht : rho.field = cyclotomicField 3 ⊔
        IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)} := by
      simpa only [if_pos hd] using htable
    obtain ⟨P, hPG, hPH, hdegree, hfield⟩ :=
      CoverThreeG23BorelR35.original_189 rho hfaithful hcardZ hcardG hinvert hd
        (fun _ => ht) D.H D.centre_le D.product D.centre_value D.orderB
        D.mu D.period D.degree_value D.period_value D.values D.attained
        (hBrauer G) (hBrauer D.H)
    exact ⟨P, hPG, by simpa only [if_pos hd] using hdegree,
      hfield.trans ht.symm, fun _ => hPH, fun hn => (hn hd).elim⟩
  · have ht : rho.field = cyclotomicField 3 := by
      simpa only [if_neg hd] using htable
    obtain ⟨P, hPG, hPZ, hdegree, hfield⟩ :=
      CoverThreeG23CentralR35.original_non189 rho hfaithful hcardZ hcardG hinvert hd
        (fun _ => ht) (hBrauer G) (hBrauer (Subgroup.center G))
    exact ⟨P, hPG, by simpa only [if_neg hd] using hdegree,
      hfield.trans ht.symm, fun he => (hd he).elim, fun _ => hPZ⟩

end Feit.CoverThreeG23OriginalUnionR43
