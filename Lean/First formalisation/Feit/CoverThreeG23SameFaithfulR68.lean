import Feit.CoverThreeG23BorelR35

/-!
The two original faithful-character branches on the SAME prescribed rho.

The table equalities and literal Borel data are explicit inputs. In particular,
`hBorel` does not assert a field for mu, a tensor matching, or a completed
character-triple relation. Constructing its original embedded subgroup and
induced-character data from published structural facts is a separate input
attachment obligation; this selector does not discharge that obligation.
-/
noncomputable section
namespace Feit.CoverThreeG23SameFaithfulR68

/-- Select the already proved original branch without changing the character.
The result retains the actual full stabilizer, ambient group, and branch fields.
This is the faithful-cover case join, not a nonfaithful or whole-family theorem. -/
theorem original_faithful
    {G B : Type*} [Group G] [Finite G]
    [IsCyclic (Subgroup.center G)] [Group B] [Finite B]
    (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.representation)
    (hcardZ : Nat.card (Subgroup.center G) = 3)
    (hcardG : Nat.card G = 12737088)
    (hinvert : ∀ a : MulAut G, a ∉ innerAutomorphisms G →
      ∀ z : Subgroup.center G, a (z : G) = (z : G)⁻¹)
    (htableNon189 : rho.degree ≠ 189 → rho.field = cyclotomicField 3)
    (htable189 : rho.degree = 189 → rho.field = cyclotomicField 3 ⊔
      IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)})
    (hcardB : Nat.card B = 78)
    (hBorel : rho.degree = 189 →
      ∃ (H : Subgroup G) (hZ : Subgroup.center G ≤ H)
        (e : H ≃* Subgroup.center G × B)
        (mu : OrdinaryIrreducibleCharacter B) (t : ℂ),
        (∀ z : Subgroup.center G, e ⟨z, hZ z.property⟩ = (z, 1)) ∧
        mu.character 1 = 6 ∧
        2 * t + 1 = (Real.sqrt 13 : ℂ) ∧
        (∀ b, mu.character b = 6 ∨ mu.character b = 0 ∨
          mu.character b = t ∨ mu.character b = -1 - t) ∧
        (∃ b, mu.character b = t) ∧ BrauerRealisationInput H)
    (hG : BrauerRealisationInput G)
    (hZ : BrauerRealisationInput (Subgroup.center G)) :
    ∃ P : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
      P.ambient = G ∧
      ((rho.degree = 189 ∧ P.pair.alpha.degree = 6 ∧
          P.pair.alpha.field = cyclotomicField 3 ⊔
            IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}) ∨
        (rho.degree ≠ 189 ∧ HEq P.lower (Subgroup.center G) ∧
          P.pair.alpha.degree = 1 ∧ P.pair.alpha.field = cyclotomicField 3)) := by
  classical
  by_cases hdegree : rho.degree = 189
  · obtain ⟨H, hZH, e, mu, t, he, hmu, hperiod, hvalues, hattained, hH⟩ :=
      hBorel hdegree
    obtain ⟨P, hPG, _hPH, hPdegree, hPfield⟩ :=
      CoverThreeG23BorelR35.original_189 rho hfaithful hcardZ hcardG hinvert
        hdegree htable189 H hZH e he hcardB mu t hmu hperiod hvalues hattained hG hH
    exact ⟨P, hPG, Or.inl ⟨hdegree, hPdegree, hPfield⟩⟩
  · obtain ⟨P, hPG, hPZ, hPdegree, hPfield⟩ :=
      CoverThreeG23CentralR35.original_non189 rho hfaithful hcardZ hcardG hinvert
        hdegree htableNon189 hG hZ
    exact ⟨P, hPG, Or.inr ⟨hdegree, hPZ, hPdegree, hPfield⟩⟩

end Feit.CoverThreeG23SameFaithfulR68
