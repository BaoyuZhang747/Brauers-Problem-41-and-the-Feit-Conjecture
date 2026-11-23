import Feit.CarterSplitRootCarrierR14

/-! Literal composition and inverse return of the original transported source
representation. Membership witnesses only supply subgroup proofs; the maps
use the actual group elements and retain the SAME coefficient space. -/
noncomputable section
namespace Feit.CarterTransportedRhoCompositionR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {d : ℕ}

theorem transportedRho_congr (J K : Finset I) (n m : G) (hnm : n = m)
    (hn : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (hm : ∀ l : C.levi K, (MulAut.conj m⁻¹) (l : G) ∈ C.levi J)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    transportedRho C J K n hn rho = transportedRho C J K m hm rho := by
  subst m
  rfl

theorem transportedRho_comp (J K M : Finset I) (n m : G)
    (hn : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (hm : ∀ l : C.levi M, (MulAut.conj m⁻¹) (l : G) ∈ C.levi K)
    (hmn : ∀ l : C.levi M, (MulAut.conj (m * n)⁻¹) (l : G) ∈ C.levi J)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    transportedRho C K M m hm (transportedRho C J K n hn rho) =
      transportedRho C J M (m * n) hmn rho := by
  apply MonoidHom.ext
  intro l
  change rho (conjugateLeviMap C J K n hn (conjugateLeviMap C K M m hm l)) =
    rho (conjugateLeviMap C J M (m * n) hmn l)
  apply congrArg rho
  apply Subtype.ext
  change n⁻¹ * (m⁻¹ * (l : G) * (m⁻¹)⁻¹) * (n⁻¹)⁻¹ =
    (m * n)⁻¹ * (l : G) * ((m * n)⁻¹)⁻¹
  group

theorem transportedRho_one (J : Finset I)
    (h : ∀ l : C.levi J, (MulAut.conj (1 : G)⁻¹) (l : G) ∈ C.levi J)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    transportedRho C J J 1 h rho = rho := by
  apply MonoidHom.ext
  intro l
  change rho (conjugateLeviMap C J J 1 h l) = rho l
  apply congrArg rho
  apply Subtype.ext
  change (1 : G)⁻¹ * (l : G) * ((1 : G)⁻¹)⁻¹ = (l : G)
  simp only [inv_one, one_mul, mul_one]

theorem transportedRho_inverse (J K : Finset I) (n : G)
    (hn : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (hi : ∀ l : C.levi J, (MulAut.conj (n⁻¹)⁻¹) (l : G) ∈ C.levi K)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    transportedRho C K J n⁻¹ hi (transportedRho C J K n hn rho) = rho := by
  apply MonoidHom.ext
  intro l
  change rho (conjugateLeviMap C J K n hn (conjugateLeviMap C K J n⁻¹ hi l)) = rho l
  apply congrArg rho
  apply Subtype.ext
  change n⁻¹ * ((n⁻¹)⁻¹ * (l : G) * ((n⁻¹)⁻¹)⁻¹) * (n⁻¹)⁻¹ = (l : G)
  group

end Feit.CarterTransportedRhoCompositionR15
