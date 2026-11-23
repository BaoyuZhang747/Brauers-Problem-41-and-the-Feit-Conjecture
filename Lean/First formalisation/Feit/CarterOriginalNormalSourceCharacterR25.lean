import Feit.CarterOriginalAmbientCoinductionR25
import Feit.CyclicLiftFiniteCyclotomicModelR16

/-! The actual normal intersection of the parabolic cyclic carrier maps
surjectively to the prescribed Levi. Pulling back the prescribed irreducible
source gives its normal character and exactly the same character-value field.
The SAME parabolic inflation restricts to this representation. No upper
extension, field equality, or normal-character realization is assumed. -/
noncomputable section
namespace Feit.CarterOriginalNormalSourceCharacterR25
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient (Ambient normal)
open CyclicLiftGeometryR14 (lower lowerEquiv)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)

local notation "HP" => carrier F.phi (C.parabolic b J) 1
local notation "K" => (normal F.phi ⊓ HP : Subgroup (Ambient F.phi))

/-- The normal intersection is the original parabolic, with its literal inl map. -/
def normalParabolicEquiv : K ≃* C.parabolic b J :=
  (MulEquiv.subgroupCongr ((inf_comm _ _).trans
    (CyclicLiftQuotientR14.intersection F.phi (C.parabolic b J) 1
      (F.parabolic_map b J) (Subgroup.one_mem _) (orderOf F.phi) rfl
      (map_one F.phi) (by simpa only [one_pow] using (C.parabolic b J).one_mem)))).trans
    (lowerEquiv F.phi (C.parabolic b J)).symm

theorem normalParabolicEquiv_value (x : K) :
    (SemidirectProduct.inl ((normalParabolicEquiv C F J x : C.parabolic b J) : G) :
      Ambient F.phi) = (x : Ambient F.phi) := by
  change ((lowerEquiv F.phi (C.parabolic b J))
    ((normalParabolicEquiv C F J) x) : Ambient F.phi) = (x : Ambient F.phi)
  exact congrArg (fun y : lower F.phi (C.parabolic b J) => (y : Ambient F.phi))
    ((lowerEquiv F.phi (C.parabolic b J)).apply_symm_apply _)

/-- The existing Levi projection on the same normal intersection. -/
def normalLeviMap : K →* C.levi J :=
  (LeviSplit.projection (hgeo.full J hJ)).comp
    (normalParabolicEquiv C F J).toMonoidHom

theorem normalLeviMap_surjective : Function.Surjective (normalLeviMap C hgeo F J hJ) := by
  intro l
  let p0 : C.parabolic b J := Subgroup.inclusion le_sup_left l
  refine ⟨(normalParabolicEquiv C F J).symm p0, ?_⟩
  change (LeviSplit.projection (hgeo.full J hJ))
    ((normalParabolicEquiv C F J) ((normalParabolicEquiv C F J).symm p0)) = l
  rw [MulEquiv.apply_symm_apply]
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact ParabolicLeviProjectionR13.projection_levi
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full J hJ).disjoint (hgeo.full J hJ).product l

variable {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho)

/-- The prescribed source pulled back to the actual normal subgroup of HP. -/
def normalCharacter : OrdinaryIrreducibleCharacter K :=
  ({ dimension := d, representation := rho, irreducible := hirr } :
    OrdinaryIrreducibleCharacter (C.levi J)).pullback
      (normalLeviMap C hgeo F J hJ) (normalLeviMap_surjective C hgeo F J hJ)

theorem normalCharacter_value (x : K) :
    (normalCharacter C hgeo F J hJ rho hirr).character x =
      rho.character (normalLeviMap C hgeo F J hJ x) := rfl

theorem normalCharacter_field :
    (normalCharacter C hgeo F J hJ rho hirr).field = characterField rho.character :=
  OrdinaryIrreducibleCharacter.pullback_field _ _ _

variable (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

include hext in
/-- Restriction of the literal prescribed inflation affords the same normal character. -/
theorem sourceInflation_normal (x : K) :
    CarterOriginalAmbientCoinductionR25.sourceInflation C hgeo F J hJ Xi
        (Subgroup.inclusion inf_le_right x) =
      (normalCharacter C hgeo F J hJ rho hirr).representation x := by
  have hx : lowerHom F.phi (C.parabolic b J) 1 (normalParabolicEquiv C F J x) =
      Subgroup.inclusion inf_le_right x :=
    Subtype.ext (normalParabolicEquiv_value C F J x)
  rw [← hx]
  exact CarterOriginalAmbientCoinductionR25.sourceInflation_lowerHom
    C hgeo F J hJ rho Xi hext (normalParabolicEquiv C F J x)

include hext in
theorem sourceInflation_normal_restriction :
    (CarterOriginalAmbientCoinductionR25.sourceInflation C hgeo F J hJ Xi).comp
        (Subgroup.inclusion (show K ≤ HP from inf_le_right)) =
      (normalCharacter C hgeo F J hJ rho hirr).representation := by
  apply MonoidHom.ext
  exact sourceInflation_normal C hgeo F J hJ rho hirr Xi hext

end Feit.CarterOriginalNormalSourceCharacterR25
