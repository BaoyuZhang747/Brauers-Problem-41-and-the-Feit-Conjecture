import Feit.FiniteRightCosetPairingR25

/-! The original same-Levi theta maps are adjoint for one source-averaged
Hermitian form and the literal right-coset induced pairings. The backward map
uses the actual inverse lift and the existing double-transport cancellation. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterSameLeviThetaPairingR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterTransportedRhoCompositionR15
open RadicalAverageTranslationR14 FiniteFunctionHermitianAverageR25
open FiniteRightCosetPairingR25

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

variable (hgeo : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

def sourcePair (f g : standardInducedSpace C hgeo J hJ rho) : ℂ :=
  inducedPair (C.parabolic b J) rho (hgeo.full J hJ).projection f g

def transportedPair (n : G)
    (hn : ∀ l : C.levi J, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (f g : standardInducedSpace C hgeo J hJ (transportedRho C J J n hn rho)) : ℂ :=
  inducedPair (C.parabolic b J) rho
    ((conjugateLeviMap C J J n hn).comp (hgeo.full J hJ).projection) f g

theorem sourcePair_value (f g : standardInducedSpace C hgeo J hJ rho) :
    sourcePair C hgeo J hJ rho f g =
      (Nat.card (C.parabolic b J) : ℂ)⁻¹ * finitePair (fun l => rho l) f.val g.val :=
  inducedPair_eq_inv_mul_finitePair (C.parabolic b J) rho (hgeo.full J hJ).projection f g

theorem transportedPair_value (n : G)
    (hn : ∀ l : C.levi J, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (f g : standardInducedSpace C hgeo J hJ (transportedRho C J J n hn rho)) :
    transportedPair C hgeo J hJ rho n hn f g =
      (Nat.card (C.parabolic b J) : ℂ)⁻¹ * finitePair (fun l => rho l) f.val g.val :=
  inducedPair_eq_inv_mul_finitePair (C.parabolic b J) rho
    ((conjugateLeviMap C J J n hn).comp (hgeo.full J hJ).projection) f g

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (u : D.W) (hu : C.imageSimple u J = J) (m : D.N)
  (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = u)

local notation "hn" => inverse_levi_mem C hBN hroot J J u hu m hm
local notation "rhoJ" => transportedRho C J J (m : G) hn rho
local notation "CP" => standardInducedSpace C hgeo J hJ rho
local notation "CQ" => standardInducedSpace C hgeo J hJ rhoJ

def thetaForward (f : CP) : CQ :=
  ⟨theta (K := ℂ) (C.radical b J) (m : G) f.val,
    full_theta_mem_lift C hBN hroot hgeo J J hJ hJ u hu m hm rho f⟩

def thetaBackward (g : CQ) : CP := by
  have hui : C.imageSimple u⁻¹ J = J :=
    (congrArg (C.imageSimple u⁻¹) hu).symm.trans
      (CarterLongestConjugationR15.imageSimple_inv C u J)
  have hmi : QuotientGroup.mk' (D.B.subgroupOf D.N) m⁻¹ = u⁻¹ := by
    rw [map_inv, hm]
  have hi : ∀ l : C.levi J,
      (MulAut.conj ((m : G)⁻¹)⁻¹) (l : G) ∈ C.levi J := by
    simpa only [Subgroup.coe_inv] using inverse_levi_mem C hBN hroot J J u⁻¹ hui m⁻¹ hmi
  refine ⟨theta (K := ℂ) (C.radical b J) (m : G)⁻¹ g.val, ?_⟩
  have hmem := full_theta_mem C hgeo J J hJ hJ (m : G)⁻¹ hi rhoJ g
  rw [transportedRho_inverse] at hmem
  exact hmem

theorem thetaForward_value (f : CP) :
    (thetaForward C hgeo J hJ rho hBN hroot u hu m hm f).val =
      theta (K := ℂ) (C.radical b J) (m : G) f.val := rfl

theorem thetaBackward_value (g : CQ) :
    (thetaBackward C hgeo J hJ rho hBN hroot u hu m hm g).val =
      theta (K := ℂ) (C.radical b J) (m : G)⁻¹ g.val := rfl

theorem theta_adjoint (f : CP) (g : CQ) :
    transportedPair C hgeo J hJ rho (m : G) hn
        (thetaForward C hgeo J hJ rho hBN hroot u hu m hm f) g =
      sourcePair C hgeo J hJ rho f
        (thetaBackward C hgeo J hJ rho hBN hroot u hu m hm g) := by
  rw [transportedPair_value, sourcePair_value, thetaForward_value, thetaBackward_value]
  apply congrArg (fun z : ℂ => (Nat.card (C.parabolic b J) : ℂ)⁻¹ * z)
  exact theta_adjoint_of_invariant (fun l => rho l) (C.radical b J) (m : G) f.val g.val
    (CarterOriginalAveragesR15.original_coind_left_invariant C hgeo J hJ rho f)
    (CarterOriginalAveragesR15.original_coind_left_invariant C hgeo J hJ rhoJ g)

end Feit.CarterSameLeviThetaPairingR25
