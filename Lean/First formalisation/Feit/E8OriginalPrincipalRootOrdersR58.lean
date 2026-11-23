import Feit.E8OriginalPrincipalWallsR58

/-! The two-root calculation needed for the SAME selected principal matrix.
Only the actual root-coroot pairings 0 and -1 occur off the diagonal.
Faithfulness of the installed weight action turns the literal reflection
formula into the product order. The original restricted-root dictionary
must supply those actual pairings; no ambient E8 base or Coxeter
classification is substituted for the selected A4-pair roots. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E8OriginalPrincipalRootOrdersR58

variable {I X Y : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] (P : RootPairing I ℚ X Y)

private theorem weyl_ext {g h : P.weylGroup}
    (he : ∀ x : X, g • x = h • x) : g = h := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  apply LinearEquiv.ext
  intro x
  exact he x

private theorem reflection_square (a : I) :
    RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P a = 1 := by
  apply weyl_ext P
  intro x
  simp only [mul_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, RootPairing.reflection_same, one_smul]

private theorem order_two (a a' : I)
    (haa' : P.pairing a a' = 0) (ha'a : P.pairing a' a = 0) :
    orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P a') = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply weyl_ext P
    intro x
    simp only [pow_two, mul_smul, one_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply,
      map_sub, map_smul, RootPairing.root_coroot'_eq_pairing,
      RootPairing.pairing_same, haa', ha'a, smul_eq_mul]
    module
  · intro he
    have hv := congrArg (fun g : P.weylGroup => P.coroot' a (g • P.root a)) he
    simp only [mul_smul, one_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply,
      map_sub, map_smul, RootPairing.root_coroot'_eq_pairing,
      RootPairing.pairing_same, haa', ha'a, smul_eq_mul] at hv
    norm_num at hv

private theorem order_three (a a' : I)
    (haa' : P.pairing a a' = -1) (ha'a : P.pairing a' a = -1) :
    orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P a') = 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply weyl_ext P
    intro x
    simp only [pow_succ, pow_zero, one_mul, mul_smul, one_smul,
      RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply, map_sub, map_smul,
      RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same,
      haa', ha'a, smul_eq_mul]
    module
  · intro he
    have hv := congrArg (fun g : P.weylGroup => P.coroot' a (g • P.root a)) he
    simp only [mul_smul, one_smul, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply,
      map_sub, map_smul, RootPairing.root_coroot'_eq_pairing,
      RootPairing.pairing_same, haa', ha'a, smul_eq_mul] at hv
    norm_num at hv

/-- Evaluate the product of the two actual reflections from their pairings. -/
theorem root_pair_order (a a' : I)
    (hsymm : P.pairing a' a = P.pairing a a')
    (hcases : a ≠ a' → P.pairing a a' = 0 ∨ P.pairing a a' = -1) :
    orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P a') =
      if a = a' then 1 else if P.pairing a a' = 0 then 2 else 3 := by
  by_cases h : a = a'
  · subst a'
    rw [reflection_square P]
    simp only [orderOf_one, ite_true]
  · rw [if_neg h]
    rcases hcases h with hz | hn
    · rw [if_pos hz]
      exact order_two P a a' hz (hsymm.trans hz)
    · have hz : P.pairing a a' ≠ 0 := by rw [hn]; norm_num
      rw [if_neg hz]
      exact order_three P a a' hn (hsymm.trans hn)

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCoxeterPresentationR17

variable {G : Type*} [Group G] [Fintype G] [Fintype I]
  [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {d : ℕ} (rho : Representation ℂ (C.levi ∅) (Fin d → ℂ))

/-- Evaluate the SAME selected Carter entry, using its exact root identities. -/
theorem selected_matrix_entry
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest ∅ rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
    (q r : T) (a a' : I)
    (hqa : q.val = relativeRoot C ∅ a) (hra : r.val = relativeRoot C ∅ a')
    (hsymm : P.pairing a' a = P.pairing a a')
    (hcases : a ≠ a' → P.pairing a a' = 0 ∨ P.pairing a a' = -1) :
    matrix C hBN hroot hgeo longest ∅ rho T hT hlin q r =
      if a = a' then 1 else if P.pairing a a' = 0 then 2 else 3 := by
  rw [E8OriginalPrincipalWallsR58.matrix_eq_root_product_order
    C hBN hroot hgeo longest rho T hT hlin q r a a' hqa hra]
  exact root_pair_order P a a' hsymm hcases

end Feit.E8OriginalPrincipalRootOrdersR58
