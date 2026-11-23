import Feit.EvenDOriginalCommonSeriesR46

/-! Transfer the precise original ordinary-series uniqueness, normalizer
covariance and coefficient Galois statements from S and M to the actual
common normal subgroups. These statements concern every original series
member, not a transported selected-character matching outcome. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonOrdinaryR47
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

variable {S : Type} [Group S] [Finite S] (chi : Irr S)
  (H : Subgroup (fullAmbient chi)) (M : Subgroup S)
  (hM : H.comap (inner chi)=M) (hcentre : Subgroup.center S=⊥)

local notation "N" => fullNormal chi
local notation "eN" => EvenDOriginalCommonNormalR46.normalEquiv chi hcentre
local notation "eM" => EvenDOriginalCommonLowerR46.lowerEquiv chi H M hM hcentre

def lowerAction (h : H) : MulAut M :=
  ((eM).trans (conjugationAction ((N).subgroupOf H) h)).trans (eM).symm

theorem domain_transport (h : H) (beta : Irr M) :
    Irr.domainConjugate (conjugationAction ((N).subgroupOf H) h)
      (pullbackIrr (eM).symm beta)=
    pullbackIrr (eM).symm (Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta) := by
  apply Irr.ext
  intro m
  simp only [Irr.domainConjugate_apply,pullbackIrr_apply,lowerAction,
    MulEquiv.trans_apply,MulEquiv.apply_symm_apply]

theorem closure_transport (beta : Irr M) :
    (fun m => (pullbackIrr (eM).symm beta).closureValue (eM m))=beta.closureValue := by
  funext m
  rw [CentralInflationTransportR34.pullback_closureValue,MulEquiv.symm_apply_apply]

variable (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
  (E : Set (Irr M)) (s : ℕ)
local notation "RN" => EvenDOriginalCommonSeriesR46.operator chi H M hM hcentre R
local notation "EN" => EvenDOriginalCommonSeriesR46.series chi H M hM hcentre E
local notation "chiN" => EvenDOriginalCommonNormalR46.upper chi hcentre

theorem unique_in_coordinates
    (hUnique : ∃! beta : Irr M, beta ∈ E ∧
      ∀ g, chi g=((-1 : cyclotomicClosure)^s * R beta.closureValue g : ℂ)) :
    ∃! theta : Irr ((N).subgroupOf H), theta ∈ EN ∧
      ∀ n, chiN n=((-1 : cyclotomicClosure)^s * RN theta.closureValue n : ℂ) := by
  obtain ⟨beta,hbeta,hunique⟩ := hUnique
  refine ⟨pullbackIrr (eM).symm beta,⟨⟨beta,hbeta.1,rfl⟩,
    EvenDOriginalCommonSeriesR46.signed_in_coordinates chi H M hM hcentre R beta s hbeta.2⟩,?_⟩
  intro theta htheta
  obtain ⟨gamma,hgamma,rfl⟩ := htheta.1
  have hsigned : ∀ g, chi g=((-1 : cyclotomicClosure)^s * R gamma.closureValue g : ℂ) := by
    intro g
    have he := htheta.2 (eN g)
    rw [EvenDOriginalCommonNormalR46.upper,pullbackIrr_apply] at he
    change chi ((eN).symm (eN g))=((-1 : cyclotomicClosure)^s *
      R (fun m => (pullbackIrr (eM).symm gamma).closureValue (eM m)) ((eN).symm (eN g)) : ℂ) at he
    rw [MulEquiv.symm_apply_apply,closure_transport chi H M hM hcentre gamma] at he
    exact he
  rw [hunique gamma ⟨hgamma,hsigned⟩]

theorem stability_in_coordinates
    (hStable : ∀ h : H, ∀ beta : Irr M, beta ∈ E →
      Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta ∈ E) :
    ∀ h : H, ∀ theta : Irr ((N).subgroupOf H), theta ∈ EN →
      Irr.domainConjugate (conjugationAction ((N).subgroupOf H) h) theta ∈ EN := by
  intro h theta htheta
  obtain ⟨beta,hbeta,rfl⟩ := htheta
  rw [domain_transport chi H M hM hcentre]
  exact ⟨_,hStable h beta hbeta,rfl⟩

theorem covariance_in_coordinates
    (hCovariance : ∀ h : H, ∀ beta : Irr M, beta ∈ E → ∀ g : S,
      R (Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta).closureValue g=
        R beta.closureValue (h.val.val g)) :
    ∀ h : H, ∀ theta : Irr ((N).subgroupOf H), theta ∈ EN → ∀ n : N,
      RN (Irr.domainConjugate (conjugationAction ((N).subgroupOf H) h) theta).closureValue n=
        RN theta.closureValue (conjugationAction N h.val n) := by
  intro h theta htheta n
  obtain ⟨beta,hbeta,rfl⟩ := htheta
  obtain ⟨g,rfl⟩ := (eN).surjective n
  rw [domain_transport chi H M hM hcentre,
    EvenDOriginalCommonNormalR46.normal_conjugation chi hcentre]
  change R (fun m => (pullbackIrr (eM).symm
      (Irr.domainConjugate (lowerAction chi H M hM hcentre h) beta)).closureValue (eM m))
      ((eN).symm (eN g))=
    R (fun m => (pullbackIrr (eM).symm beta).closureValue (eM m))
      ((eN).symm (eN (h.val.val g)))
  rw [closure_transport chi H M hM hcentre,closure_transport chi H M hM hcentre,
    MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  exact hCovariance h beta hbeta g

theorem galois_in_coordinates
    (hGalois : ∀ beta : Irr M, beta ∈ E →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : S),
        R (fun m => tau (beta.closureValue m)) g=tau (R beta.closureValue g)) :
    ∀ theta : Irr ((N).subgroupOf H), theta ∈ EN →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        RN (fun m => tau (theta.closureValue m)) n=tau (RN theta.closureValue n) := by
  intro theta htheta tau n
  obtain ⟨beta,hbeta,rfl⟩ := htheta
  change R (fun m => tau ((pullbackIrr (eM).symm beta).closureValue (eM m))) ((eN).symm n)=
    tau (R (fun m => (pullbackIrr (eM).symm beta).closureValue (eM m)) ((eN).symm n))
  simp_rw [CentralInflationTransportR34.pullback_closureValue,MulEquiv.symm_apply_apply]
  exact hGalois beta hbeta tau _

end Feit.EvenDOriginalCommonOrdinaryR47
