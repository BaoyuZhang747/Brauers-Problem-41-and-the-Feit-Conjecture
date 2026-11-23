import Feit.OriginalParabolicCoefficientCovarianceR13
import Feit.InvariantLowerCoefficientOperatorsR13

/-! The SAME lower coefficient model on the original intersection supplies
both parabolic coefficient actions and their covariance. A normal semilinear
return commutes with both inflations through their actual Levi projections. -/
noncomputable section
namespace Feit.OriginalParabolicCoefficientModelR13
open ParabolicLeviProjectionR13 OrdinaryInductionPacketTotalR6
open OriginalParabolicCoefficientCovarianceR13 (conjugation_mem intersection_conjugation)
open InvariantLowerFiniteCoverR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (H N : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (Feit.conjugationAction (N.subgroupOf H) h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover (N.subgroupOf H) τ hinv))

local notation "K" => cyclotomicClosure
local notation "W" => Fin (Module.finrank ℂ V) → K
local notation "Normal" => InvariantLowerCyclotomicModelR13.normal (N.subgroupOf H) τ hinv hB
local notation "Lower" => InvariantLowerCoefficientOperatorsR13.operator (N.subgroupOf H) τ hinv hB

def leviRepresentation : Representation K (H.subgroupOf N) W :=
  (InvariantLowerCyclotomicModelR13.normal (N.subgroupOf H) τ hinv hB).comp
    (intersectionEquiv H N).toMonoidHom

theorem lower_covariance (h : H) (l : H.subgroupOf N) (x : W) :
    (Lower h : Module.End K W) (leviRepresentation H N τ hinv hB l x) =
      leviRepresentation H N τ hinv hB
        (restrictMap (Feit.conjugationAction N (h : A)).toMonoidHom
          (H.subgroupOf N) (H.subgroupOf N) (conjugation_mem H N h) l)
        ((Lower h : Module.End K W) x) := by
  change (Lower h : Module.End K W) (Normal (intersectionEquiv H N l) x) =
    Normal (intersectionEquiv H N
      (restrictMap (Feit.conjugationAction N (h : A)).toMonoidHom
        (H.subgroupOf N) (H.subgroupOf N) (conjugation_mem H N h) l))
      ((Lower h : Module.End K W) x)
  rw [intersection_conjugation]
  exact LinearMap.congr_fun
    (InvariantLowerCoefficientOperatorsR13.operator_covariance
      (N.subgroupOf H) τ hinv hB h (intersectionEquiv H N l)) x

variable (P U P' U' : Subgroup N)
  (hLP : H.subgroupOf N ≤ P) (hUP : U ≤ P)
  (hdis : (H.subgroupOf N) ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  [(U.subgroupOf P).Normal]
  (hLP' : H.subgroupOf N ≤ P') (hUP' : U' ≤ P')
  (hdis' : (H.subgroupOf N) ⊓ U' = ⊥)
  (hfactor' : ∀ p : P', ∃ l : H.subgroupOf N, ∃ u : U', (p : N) = l * u)
  [(U'.subgroupOf P').Normal]

theorem operator_inflate_covariance (h : H)
    (hP : P.map (Feit.conjugationAction N (h : A)).toMonoidHom = P')
    (hU : ∀ x ∈ U, Feit.conjugationAction N (h : A) x ∈ U') (p : P) (x : W) :
    (Lower h : Module.End K W)
      (inflate P (H.subgroupOf N) U hLP hUP hdis hfactor
        (leviRepresentation H N τ hinv hB) p x) =
      inflate P' (H.subgroupOf N) U' hLP' hUP' hdis' hfactor'
        (leviRepresentation H N τ hinv hB)
        (CoinducedAutomorphismTransportR13.subgroupEquiv
          (Feit.conjugationAction N (h : A)) P P' hP p)
        ((Lower h : Module.End K W) x) := by
  have hp : ∀ y ∈ P, Feit.conjugationAction N (h : A) y ∈ P' := by
    intro y hy
    rw [← hP]
    exact ⟨y, hy, rfl⟩
  have he : restrictMap (Feit.conjugationAction N (h : A)).toMonoidHom P P' hp p =
      CoinducedAutomorphismTransportR13.subgroupEquiv
        (Feit.conjugationAction N (h : A)) P P' hP p := Subtype.ext rfl
  rw [← he]
  exact ParabolicInflationCovarianceR13.inflate_covariance
    P (H.subgroupOf N) U hLP hUP hdis hfactor
    P' (H.subgroupOf N) U' hLP' hUP' hdis' hfactor'
    (Feit.conjugationAction N (h : A)).toMonoidHom hp (conjugation_mem H N h) hU
    (leviRepresentation H N τ hinv hB) (leviRepresentation H N τ hinv hB)
    (Lower h : Module.End K W) (lower_covariance H N τ hinv hB h) p x

theorem semilinear_inflate_commutes (γ : K ≃+* K)
    (T : W ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (hT : ∀ l x, T (Normal l x) = Normal l (T x)) (p : P) (x : W) :
    T (inflate P (H.subgroupOf N) U hLP hUP hdis hfactor
      (leviRepresentation H N τ hinv hB) p x) =
    inflate P (H.subgroupOf N) U hLP hUP hdis hfactor
      (leviRepresentation H N τ hinv hB) p (T x) := by
  exact hT (intersectionEquiv H N (projection P (H.subgroupOf N) U hLP hUP hdis hfactor p)) x

end Feit.OriginalParabolicCoefficientModelR13
