import Feit.CarterOriginalFixedPairR26

/-! Bounded diagnostic of the actual inflation/projection witness costs.
No manuscript endpoint or new background input is asserted. -/
noncomputable section
namespace Feit.CarterInflationWitnessDiagnosticR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOriginalCharacterExtensionR25 CyclicAutomorphismAmbient
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

private def actualProjection : carrier F.phi (C.parabolic b J) 1 →*
    carrier F.phi (C.levi J) 1 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact CyclicLiftLeviProjectionR25.cyclicProjection F.phi
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J)

local notation "HP" => carrier F.phi (C.parabolic b J) 1
local notation "HL" => carrier F.phi (C.levi J) 1
local notation "pr" => actualProjection C hgeo F J hJ
local notation "incl" => CyclicLiftLeviProjectionR25.inclusion F.phi
  (C.parabolic b J) (C.levi J) le_sup_left
local notation "proj" => (SemidirectProduct.rightHom : Ambient F.phi →* Subgroup.zpowers F.phi)
local notation "Lhat" => Irr.ofOrdinary
  (CyclicLiftFiniteCyclotomicModelR16.ordinary F.phi (C.levi J) 1 rho Xi hext hirr)

theorem value_check (h : HP) :
    inflatedCharacter C F J hJ rho hirr Xi hext hgeo h = (Lhat) ((pr) h) := rfl

theorem right_original_check (h : HP) :
    (proj) ((pr) h : Ambient F.phi) = (proj) (h : Ambient F.phi) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact congrArg (quotientEquiv F.phi)
    (CyclicLiftLeviProjectionR25.projection_ambient_quotient F.phi
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) h)

theorem right_rewrite_check (h : HP) :
    (proj) ((pr) h : Ambient F.phi) = (proj) (h : Ambient F.phi) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  have hq := congrArg (quotientEquiv F.phi)
    (CyclicLiftLeviProjectionR25.projection_ambient_quotient F.phi
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) h)
  change ((pr) h : Ambient F.phi).right = (h : Ambient F.phi).right
  simpa only [CyclicAutomorphismAmbient.quotientEquiv_mk] using hq

theorem retraction_check (h : HL) : (pr) ((incl) h) = h := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact CyclicLiftLeviProjectionR25.projection_inclusion F.phi
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) h

theorem inclusion_right_check (h : HL) :
    (proj) ((incl) h : Ambient F.phi) = (proj) (h : Ambient F.phi) := rfl

end Feit.CarterInflationWitnessDiagnosticR28
