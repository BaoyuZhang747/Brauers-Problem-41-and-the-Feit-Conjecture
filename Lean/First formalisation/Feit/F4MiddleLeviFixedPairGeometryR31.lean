import Feit.CarterStableWallOutsideParabolicR16
import Feit.G2OriginalFaithfulAmbientR28
import Feit.CyclicSquareAmbientR19

/-! The three geometric premises of the original middle-Levi fixed-pair
application. Properness follows from the same nontrivial relative generator.
Finite centre and square-field/inner disjointness follow from the same
automorphism recognition, not from a supplied inertia equality. -/
noncomputable section
namespace Feit.F4MiddleLeviFixedPairGeometryR31
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

section Parabolic
variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct hroot hgeo pin in
theorem parabolic_lt_top_of_pairStabilizes (J : Finset I) (hJ : J ⊆ b.support)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (w : D.W) (hpair : pairStabilizes C J rho w) (hne : w ≠ 1) :
    C.parabolic b J < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply hne
  apply CarterStableWallOutsideParabolicR16.eq_one_of_stable_lift_mem
    C hBN hproduct hroot hgeo pin J hJ w hpair.1
  rw [he]
  exact Subgroup.mem_top _
end Parabolic

section OriginalAutomorphisms
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient
variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr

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
theorem square_outer_inf_inner_eq_bot :
    Subgroup.zpowers (phi ^ 2) ⊓ (MulAut.conj : S →* MulAut S).range = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  apply Subgroup.mem_bot.mpr
  obtain ⟨g, hg⟩ := ha.2
  let t : Subgroup.zpowers phi :=
    CyclicSquareAmbientR19.automorphismInclusion phi ⟨a, ha.1⟩
  have he : A.equivalence (SemidirectProduct.inr t) =
      A.equivalence (SemidirectProduct.inl g) := by
    rw [G2OriginalFaithfulAmbientR28.equivalence_inr sigma f hr A, A.normal_value]
    exact hg.symm
  exact congrArg (fun z : Ambient phi => (z.right : MulAut S))
    (A.equivalence.injective he)
end OriginalAutomorphisms

#check parabolic_lt_top_of_pairStabilizes
#check center_eq_bot
#check square_outer_inf_inner_eq_bot

end Feit.F4MiddleLeviFixedPairGeometryR31
