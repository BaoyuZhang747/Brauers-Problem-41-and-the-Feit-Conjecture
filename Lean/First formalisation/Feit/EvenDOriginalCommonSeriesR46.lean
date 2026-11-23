import Feit.EvenDOriginalCommonLowerR46

/-! Ordinary induction and its rational series in the actual common normal
coordinates. The operator is defined from the original S and M operator.
The branch source clauses required by the full-triality theorem are deduced
from original signed induction, geometric conjugacy covariance and inverse
dual series transport; they are not postulated as matching equations. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonSeriesR46
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (hM : H.comap (inner chi)=M) (hcentre : Subgroup.center S=⊥)

local notation "N" => fullNormal chi
local notation "eN" => EvenDOriginalCommonNormalR46.normalEquiv chi hcentre
local notation "eM" => EvenDOriginalCommonLowerR46.lowerEquiv chi H M hM hcentre

/-- The original ordinary operator, expressed in literal inner-S and
normalizer-intersection coordinates. -/
def operator
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)) :
    ((N).subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure) where
  toFun f n := R (fun m => f (eM m)) ((eN).symm n)
  map_add' f g := by
    funext n
    change R ((fun m => f (eM m))+(fun m => g (eM m))) ((eN).symm n)=_
    rw [map_add]
    rfl
  map_smul' z f := by
    funext n
    change R (z • (fun m => f (eM m))) ((eN).symm n)=_
    rw [map_smul]
    rfl

def series (E : Set (Irr M)) : Set (Irr ((N).subgroupOf H)) :=
  pullbackIrr (eM).symm '' E

theorem signed_in_coordinates
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (theta : Irr M) (s : ℕ)
    (hs : ∀ g, chi g=((-1 : cyclotomicClosure)^s * R theta.closureValue g : ℂ)) :
    ∀ n, EvenDOriginalCommonNormalR46.upper chi hcentre n=
      ((-1 : cyclotomicClosure)^s *
        operator chi H M hM hcentre R (pullbackIrr (eM).symm theta).closureValue n : ℂ) := by
  intro n
  have hc : (fun m => (pullbackIrr (eM).symm theta).closureValue (eM m))=
      theta.closureValue := by
    funext m
    rw [CentralInflationTransportR34.pullback_closureValue,MulEquiv.symm_apply_apply]
  rw [EvenDOriginalCommonNormalR46.upper,pullbackIrr_apply]
  change chi ((eN).symm n)=((-1 : cyclotomicClosure)^s *
    R (fun m => (pullbackIrr (eM).symm theta).closureValue (eM m)) ((eN).symm n) : ℂ)
  rw [hc]
  exact hs _

variable {B : Type} [Group B]
  (a : B →* MulAut S) (M0 : Subgroup S) (b : B →* MulAut M0)
  (hab : ∀ z m, (b z m : S)=a z m)
  (hchi : ∀ z g, chi (a z g)=chi g)
  (c : S) (hConj : M0.map (MulAut.conj c).toMonoidHom=M)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)

local notation "N0" => EvenDOriginalAmbientFibreR44.normal a
local notation "L0" => EvenDOriginalAmbientFibreR44.lower a M0 b hab
local notation "phi" => embedding a chi hchi c
local notation "L" => Subgroup.map phi L0
local notation "hN" => EvenDOriginalCommonLowerR46.original_branch_contains_normal
  chi H M hM a M0 b hab hchi c hConj
local notation "e0" => EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M0 b hab
local notation "em" => EvenDOriginalEmbeddedFibreR46.lowerNormalEquiv N0 L0 N phi
  (embedding_injective a chi hchi c hcentre houter) (original_normal_image a chi hchi c)
local notation "ec" => EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 M c hConj

theorem original_branch_source
    (hLH : L ≤ H)
    (R0 : (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (E0 : Set (Irr M0)) (E : Set (Irr M))
    (theta0 : Irr M0) (hTheta : theta0 ∈ E0)
    (s0 s : ℕ) (hSign : (-1 : cyclotomicClosure)^s0=(-1 : cyclotomicClosure)^s)
    (hSeries : ∀ beta : Irr M0, beta ∈ E0 → pullbackIrr (ec).symm beta ∈ E)
    (hCovariance : ∀ beta : Irr M0, beta ∈ E0 → ∀ g : S,
      R (fun m => beta.closureValue ((ec).symm m)) g=R0 beta.closureValue (c⁻¹*g*c))
    (hOriginal : ∀ g, chi g=((-1 : cyclotomicClosure)^s0 * R0 theta0.closureValue g : ℂ)) :
    let theta := pullbackIrr
      (EvenDOriginalCommonFibreTransportR46.normalEquiv N H L hLH hN).symm
      (pullbackIrr (em).symm (pullbackIrr (e0).symm theta0))
    theta ∈ series chi H M hM hcentre E ∧
      ∀ n, EvenDOriginalCommonNormalR46.upper chi hcentre n=
        ((-1 : cyclotomicClosure)^s * operator chi H M hM hcentre R theta.closureValue n : ℂ) := by
  dsimp only
  rw [EvenDOriginalCommonLowerR46.original_lower_transport
    chi H M hM a M0 b hab hchi c hConj hcentre houter hLH]
  obtain ⟨hE,hs⟩ := EvenDOriginalConjugatedSeriesR46.transported_original_source
    M0 M c hConj R0 R E0 E chi theta0 hTheta s0 s hSign hSeries hCovariance hOriginal
  refine ⟨⟨pullbackIrr (ec).symm theta0,hE,rfl⟩,?_⟩
  exact signed_in_coordinates chi H M hM hcentre R (pullbackIrr (ec).symm theta0) s hs

end Feit.EvenDOriginalCommonSeriesR46
