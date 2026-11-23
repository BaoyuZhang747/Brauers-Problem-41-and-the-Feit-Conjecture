import Feit.CarterRepresentativeDefectR15
import Feit.InflatedCarterTerminalR14

/-! The original field action and Weyl order discharge the terminal source
power hypotheses for the SAME chosen extension and inflated coinduced space.
This is the final representative calculation, not a theta-word collapse. -/
noncomputable section
namespace Feit.CarterOriginalSourceCancellationR15
open CarterSplitRootCarrierR14
open ParabolicLeviProjectionR13 (inflate)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k]
  (pin : SplitFieldPinning C k) (F : FieldAction C pin)
  {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (J : Finset I)
  [((C.radical b J).subgroupOf (C.parabolic b J)).Normal]
  (hdis : C.levi J ⊓ C.radical b J = ⊥)
  (hfactor : ∀ p : C.parabolic b J, ∃ l : C.levi J, ∃ v : C.radical b J,
    (p : G) = (l : G) * (v : G))
  (ρ : Representation K (C.levi J) V) (u : D.W)
  (Ξ : Representation K
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) V)
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)

local notation "ρP" => inflate (C.parabolic b J) (C.levi J) (C.radical b J)
  le_sup_left le_sup_right hdis hfactor ρ

include hext in
theorem source_power_cancel (r : ℕ) (horder : orderOf F.phi = r) (hu : u ^ r = 1)
    (f : Representation.coindV (C.parabolic b J).subtype ρP) (x : G) :
    ((CyclicLiftSourceTransportR14.sourceUnit F.phi (C.levi J)
        (C.representative u) Ξ).val ^ r)
      (RadicalAverageTranslationR14.theta (K := K) (C.radical b J)
        (C.representative u ^ r) f.val x) = f.val x := by
  exact InflatedCarterTerminalR14.source_power_cancel
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right hdis hfactor ρ F.phi (C.representative u) Ξ hext
    r horder (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hu) f x

end Feit.CarterOriginalSourceCancellationR15
