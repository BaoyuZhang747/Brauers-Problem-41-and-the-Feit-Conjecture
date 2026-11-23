import Feit.CarterOppositionRadicalExchangeR25
import Feit.CyclicLiftInflatedSourceR14
import Feit.CyclicLiftSourceHermitianR25
import Feit.FiniteRightCosetPairingR25

/-! The literal C_h exchanges the two original inflated induced spaces and
preserves their usual coset pairings for the SAME chosen extension Xi.
The two directions use the same C_h, not its inverse. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterOppositeSourceIsometryR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14 CarterNegativeBaseR16
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open FiniteFunctionHermitianAverageR25 FiniteRightCosetPairingR25

section Pairing
variable {G : Type*} [Group G] [Fintype G] {L U : Subgroup G}
  (h : LeviSplit L U) (phi : MulAut G) (n : G) {d : ℕ}
  (Xi : Representation ℂ (carrier phi L n) (Fin d → ℂ))
  (rho : Representation ℂ L (Fin d → ℂ))
  (hext : ∀ l : L, Xi (lowerHom phi L n l) = rho l)

local instance carrierFintype : Fintype (carrier phi L n) := Fintype.ofFinite _

def splitView (f : Representation.coindV (L ⊔ U).subtype (rho.comp h.projection)) :
    Representation.coindV (L ⊔ U).subtype
      (Xi.comp ((lowerHom phi L n).comp h.projection)) := by
  refine ⟨f.val, ?_⟩
  intro p x
  change f.val ((p : G) * x) = Xi (lowerHom phi L n (h.projection p)) (f.val x)
  rw [hext]
  exact f.property p x

def splitPair (f g : Representation.coindV (L ⊔ U).subtype (rho.comp h.projection)) : ℂ :=
  inducedPair (L ⊔ U) Xi ((lowerHom phi L n).comp h.projection)
    (splitView h phi n Xi rho hext f) (splitView h phi n Xi rho hext g)

theorem splitPair_value
    (f g : Representation.coindV (L ⊔ U).subtype (rho.comp h.projection)) :
    splitPair h phi n Xi rho hext f g = (Nat.card (↥(L ⊔ U)) : ℂ)⁻¹ *
      CyclicLiftSourceHermitianR25.sourcePair phi L n Xi f.val g.val :=
  inducedPair_eq_inv_mul_finitePair (L ⊔ U) Xi _ _ _
end Pairing

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hpos : LeviSplit (C.levi J) (C.radical b J)) {d : ℕ}
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l)

local notation "L" => C.levi J
local notation "Uplus" => C.radical b J
local notation "Uminus" => C.radical (negativeBase P b) J
local notation "Pplus" => C.parabolic b J
local notation "Pminus" => C.parabolic (negativeBase P b) J
local notation "hneg" => negative_split C longest J hJ hminus hBN hroot n hn hpos
local notation "alpha" => action F.phi (CyclicLiftGeometryR14.lift F.phi (n : G))
local notation "Rplus" => Representation.coind (Subgroup.subtype Pplus) (rho.comp hpos.projection)
local notation "Rminus" => Representation.coind (Subgroup.subtype Pminus) (rho.comp (LeviSplit.projection hneg))

def toOpposite : Representation.Equiv Rplus ((Rminus).comp (alpha).toMonoidHom) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact CyclicLiftInflatedSourceR14.coinducedEquiv F.phi L (n : G)
    (F.levi_map J) (lift_normalizes_levi C longest J hJ hminus hBN hroot n hn)
    Xi rho hext Pplus Uplus Pminus Uminus
    le_sup_left le_sup_right hpos.disjoint hpos.product
    le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
    (by simpa only [action_lift] using
      action_positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
    (by
      intro x hx
      rw [action_lift]
      rw [← action_positive_radical_map C longest J hJ hminus hBN hroot n hn F]
      exact ⟨x, hx, rfl⟩)

def fromOpposite : Representation.Equiv Rminus ((Rplus).comp (alpha).toMonoidHom) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact CyclicLiftInflatedSourceR14.coinducedEquiv F.phi L (n : G)
    (F.levi_map J) (lift_normalizes_levi C longest J hJ hminus hBN hroot n hn)
    Xi rho hext Pminus Uminus Pplus Uplus
    le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
    le_sup_left le_sup_right hpos.disjoint hpos.product
    (by simpa only [action_lift] using
      action_negative_parabolic_map C longest J hJ hminus hBN hroot n hn F)
    (by
      intro x hx
      rw [action_lift]
      rw [← action_negative_radical_map C longest J hJ hminus hBN hroot n hn F]
      exact ⟨x, hx, rfl⟩)

local notation "forward" => toOpposite C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext
local notation "backward" => fromOpposite C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext

theorem toOpposite_value
    (f : Representation.coindV (Subgroup.subtype Pplus) (rho.comp hpos.projection)) :
    (forward f).val = raw F.phi L (n : G) Xi f.val := rfl

theorem fromOpposite_value
    (f : Representation.coindV (Subgroup.subtype Pminus) (rho.comp (LeviSplit.projection hneg))) :
    (backward f).val = raw F.phi L (n : G) Xi f.val := rfl

theorem toOpposite_right (g : G)
    (f : Representation.coindV (Subgroup.subtype Pplus) (rho.comp hpos.projection)) :
    forward (Rplus g f) = Rminus (alpha g) (forward f) :=
  Representation.IntertwiningMap.isIntertwining Rplus ((Rminus).comp (alpha).toMonoidHom)
    (forward).toIntertwiningMap g f

theorem fromOpposite_right (g : G)
    (f : Representation.coindV (Subgroup.subtype Pminus) (rho.comp (LeviSplit.projection hneg))) :
    backward (Rminus g f) = Rplus (alpha g) (backward f) :=
  Representation.IntertwiningMap.isIntertwining Rminus ((Rplus).comp (alpha).toMonoidHom)
    (backward).toIntertwiningMap g f

theorem toOpposite_isometry
    (f g : Representation.coindV (Subgroup.subtype Pplus) (rho.comp hpos.projection)) :
    splitPair hneg F.phi (n : G) Xi rho hext (forward f) (forward g) =
      splitPair hpos F.phi (n : G) Xi rho hext f g := by
  calc
    _ = (Nat.card Pminus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
        (n : G) Xi (forward f).val (forward g).val :=
      splitPair_value hneg F.phi (n : G) Xi rho hext (forward f) (forward g)
    _ = (Nat.card Pplus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
        (n : G) Xi f.val g.val := by
      change (Nat.card Pminus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
        (n : G) Xi (raw F.phi L (n : G) Xi f.val) (raw F.phi L (n : G) Xi g.val) =
          (Nat.card Pplus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
            (n : G) Xi f.val g.val
      rw [CyclicLiftSourceHermitianR25.raw_isometry,
        parabolic_card_eq C longest J hJ hminus hBN hroot n hn]
    _ = _ := (splitPair_value hpos F.phi (n : G) Xi rho hext f g).symm

theorem fromOpposite_isometry
    (f g : Representation.coindV (Subgroup.subtype Pminus) (rho.comp (LeviSplit.projection hneg))) :
    splitPair hpos F.phi (n : G) Xi rho hext (backward f) (backward g) =
      splitPair hneg F.phi (n : G) Xi rho hext f g := by
  calc
    _ = (Nat.card Pplus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
        (n : G) Xi (backward f).val (backward g).val :=
      splitPair_value hpos F.phi (n : G) Xi rho hext (backward f) (backward g)
    _ = (Nat.card Pminus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
        (n : G) Xi f.val g.val := by
      change (Nat.card Pplus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
        (n : G) Xi (raw F.phi L (n : G) Xi f.val) (raw F.phi L (n : G) Xi g.val) =
          (Nat.card Pminus : ℂ)⁻¹ * CyclicLiftSourceHermitianR25.sourcePair F.phi L
            (n : G) Xi f.val g.val
      rw [CyclicLiftSourceHermitianR25.raw_isometry,
        parabolic_card_eq C longest J hJ hminus hBN hroot n hn]
    _ = _ := (splitPair_value hneg F.phi (n : G) Xi rho hext f g).symm

end Feit.CarterOppositeSourceIsometryR25
