import Feit.E7A1D6RawBranchesFullCoverR55
import Feit.E7OriginalDiagonalTorusGeometryR55

/-! Construct the principal raw branch data from the SAME primitive diagonal
map and fixed-point image. Only the seven original HC fields remain supplied;
the actual Tdelta and its three laws are constructed here. The fixed-point
identification is an explicit equivalence to the actual root-carrier group,
and its mapped image is the SAME S. Original E7 model population is separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrincipalDiagonalDataR55
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)
open E7A1D6PrincipalFixedUpperR54 (complexLine)
open E7OddConnectedInvolutionSeriesR39

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (S : Subgroup G)

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)

open CentralQuotientFixedObstruction

def original_principal_data
    (chi : Irr G) (J : Finset I) (hJ : J ⊆ b.support)
    (theta : C.levi J →* ℚˣ)
    (hcusp : Cuspidal C J (linearCharacterRepresentation (complexLine theta)))
    (hinv : ∀ l, theta (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
      (Subgroup.one_mem _) l) = theta l)
    (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C (geo) J hJ
          (linearCharacterRepresentation (complexLine theta)))).character
      (chi : G → ℂ) ≠ 0)
    {Gbar L : Type*} [Group Gbar] [CommGroup L]
    (Cbar : Subgroup Gbar) [Cbar.Normal] (Fbar : Gbar →* Gbar)
    (hfix : ∀ c ∈ Cbar, Fbar c = c) (hcentral : Cbar ≤ Subgroup.center Gbar)
    (f : L →* L) (mu : L →* Gbar) (hmu : Function.Injective mu)
    (hF : ∀ c, Fbar (mu c) = mu (f c))
    (eta : sourceFixed f →* targetFixed Cbar Fbar hfix)
    (hproject : ∀ a : sourceFixed f, ∀ c : L, c * c = (a : L) →
      QuotientGroup.mk' Cbar (mu c) = (eta a).val)
    (hroots : ∀ a : sourceFixed f, ∃ c : L, c * c = (a : L))
    (e : targetFixed Cbar Fbar hfix ≃* G)
    (hS : (fixedProjection Cbar Fbar hfix).range.map e.toMonoidHom = S)
    (sigma : MulAut (sourceFixed f))
    (hcov : ∀ a, F.phi (e (eta a)) = e (eta (sigma a)))
    (hindex : Nat.card (G ⧸ S) = 2)
    (a : sourceFixed f) (ha : ¬IsSquare a)
    (x y : G) (hx : x ∈ S) (hy : y ∈ S) (hxy : x * y ≠ y * x) :
    E7A1D6RawBranchesFullCoverR55.PrincipalData C hstruct hroot hlevi F S chi := by
  let etaG : sourceFixed f →* G := e.toMonoidHom.comp eta
  have hout : etaG a ∉ S := by
    intro hm
    have hmap : e (eta a) ∈ (fixedProjection Cbar Fbar hfix).range.map e.toMonoidHom := by
      rw [hS]
      exact hm
    have hfixed : eta a ∈ (fixedProjection Cbar Fbar hfix).range :=
      (Subgroup.mem_map_iff_mem e.injective).mp hmap
    exact ha ((E7OriginalDiagonalSquareGateR55.original_square_gate
      Cbar Fbar hfix hcentral f mu hmu hF eta hproject hroots a).mp hfixed)
  have hindex' : S.index = 2 := by
    simpa only [Subgroup.index_eq_card] using hindex
  exact {
    J := J
    hJ := hJ
    theta := theta
    hcusp := hcusp
    hinv := hinv
    hchi := hchi
    hocc := hocc
    Tdelta := etaG.range
    hTdelta := E7OriginalDiagonalTorusGeometryR55.original_range_stable
      etaG F.phi sigma hcov
    hcover := E7OriginalDiagonalTorusGeometryR55.original_supplement
      S etaG hindex' a hout
    hproper := E7OriginalDiagonalTorusGeometryR55.original_proper_intersection
      S etaG x y hx hy hxy }

end Feit.E7A1D6PrincipalDiagonalDataR55
