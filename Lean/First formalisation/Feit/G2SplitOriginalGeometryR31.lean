import Feit.G2OriginalIsolatedOddR29
import Feit.F4MiddleLeviFixedPairGeometryR31
import Feit.CarterGammaAlternatingNormalFormsR17
import Feit.CarterPrincipalSL2KernelR19
import Feit.CarterGlobalLongestR15
import Feit.CarterOppositionQuotientR24
import Feit.G2SplitCubicConditionsR31

/-! Geometric premises for the same ordinary split cubic application.
Recognition uses the full ordinary field factor. The chosen opposition lift
is preserved, including its torus square and its possibly nontrivial fth power. -/
noncomputable section
namespace Feit.G2SplitOriginalGeometryR31
set_option Elab.async false

open CyclicAutomorphismAmbient G2OriginalIsolatedOddR29
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

section OrdinaryAutomorphisms
variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S) (f : ℕ)
  (A : FieldRecognition phi f)

include A in
theorem center_eq_bot : Subgroup.center S = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  apply Subgroup.mem_bot.mpr
  have hc : MulAut.conj g = (1 : MulAut S) := by
    apply MulEquiv.ext
    intro x
    change g * x * g⁻¹ = x
    rw [← Subgroup.mem_center_iff.mp hg x, mul_inv_cancel_right]
  have he : A.equivalence (SemidirectProduct.inl g) = A.equivalence 1 := by
    rw [A.normal_value, hc, map_one]
  exact congrArg (fun z : Ambient phi => z.left) (A.equivalence.injective he)

include A in
theorem outer_inf_inner_eq_bot :
    Subgroup.zpowers phi ⊓ (MulAut.conj : S →* MulAut S).range = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  apply Subgroup.mem_bot.mpr
  obtain ⟨g, hg⟩ := ha.2
  let t : Subgroup.zpowers phi := ⟨a, ha.1⟩
  have he : A.equivalence (SemidirectProduct.inr t) =
      A.equivalence (SemidirectProduct.inl g) := by
    rw [equivalence_inr phi f A, A.normal_value]
    exact hg.symm
  exact congrArg (fun z : Ambient phi => (z.right : MulAut S))
    (A.equivalence.injective he)
end OrdinaryAutomorphisms

section OriginalGeometry
variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem borel_and_torus_proper {p : ℕ} (hBN : SplitBNAxioms C p)
    (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
    (hgeo : LeviGeometry C) {k : Type*} [Field k] [Fintype k]
    (pin : SplitFieldPinning C k) (longest : SubsystemLongestChoices C)
    {d : ℕ} (rho : Representation ℂ (C.levi ∅) (Fin d → ℂ))
    (T : Finset (X ⧸ C.rootSpan ∅)) [Nonempty T]
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest ∅ rho) :
    C.parabolic b ∅ < ⊤ ∧ C.levi ∅ < ⊤ := by
  classical
  let i : T := Classical.choice inferInstance
  have hp := CarterGammaCanonicalReflectionR17.chosen_pair
    C hBN hroot hgeo longest ∅ rho i (hT i i.property)
  have hn := CarterGammaAlternatingNormalFormsR17.simpleReflection_ne_one
    C hBN hroot hgeo longest ∅ rho T hT i
  have hproper := F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes
    C hBN hproduct hroot (CarterOffGammaRawReverseR15.standardGeometry C hgeo) pin ∅ (Finset.empty_subset _)
    rho _ hp hn
  exact ⟨hproper, lt_of_le_of_lt le_sup_left hproper⟩

theorem opposition_empty (longest : StandardLongestChoices C) :
    CarterOppositionQuotientR24.opposition C longest ∅ = C.longest := by
  rw [CarterOppositionQuotientR24.opposition,
    CarterPrincipalSL2KernelR19.longest_empty C longest, mul_one]

theorem canonical_lift_conditions {k : Type*} [Field k] [Fintype k]
    {pin : SplitFieldPinning C k} (F : FieldAction C pin)
    (longest : StandardLongestChoices C) (f : ℕ) (hf : Even f) :
    let n := C.representative (CarterOppositionQuotientR24.opposition C longest ∅)
    n ∈ Subgroup.normalizer (C.levi ∅ : Set G) ∧
      F.phi n = n ∧ n ^ f ∈ C.levi ∅ := by
  dsimp only
  rw [opposition_empty C longest]
  have hn := CarterMovingRootGroupsR15.normalizer_torus (D := D)
    (C.lift C.longest).property
  refine ⟨?_, F.fixes_representatives C.longest, ?_⟩
  · simpa only [CarterTorusPCoreR15.levi_empty C, RootCoordinates.representative] using hn
  · rw [CarterTorusPCoreR15.levi_empty C]
    exact G2SplitCubicConditionsR31.power_mem_of_even D.T (C.representative C.longest)
      (CarterRepresentativeDefectR15.power_mem_torus C C.longest 2
        (CarterGlobalLongestR15.longest_square C)) f hf
end OriginalGeometry

#check center_eq_bot
#check outer_inf_inner_eq_bot
#check borel_and_torus_proper
#check opposition_empty
#check canonical_lift_conditions

end Feit.G2SplitOriginalGeometryR31
