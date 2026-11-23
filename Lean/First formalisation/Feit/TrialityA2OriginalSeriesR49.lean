import Feit.TrialityA2OriginalParameterR49
import Feit.TrialityA2EvenSourceR48

/-! Original T4 series binding. Published Galois/field covariance is stated
at powers prime to the order of the SAME parameter. Its literal torus
period derives order three, hence stability of the original three-label
series. Central duality identifies the SAME lower line and preserves order.
No individual rationality, invariance or order-three line is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalSeriesR49
open EvenDTrialityA2InvarianceR44 TrialityA2OriginalParameterR49

structure SeriesInput {T G A : Type} [Group T] [Group G] [Finite G] [Group A]
    (action : A →* MulAut G) (chi : Label → Irr G) (t : T) where
  brauer : BrauerRealisationInput G
  series : T → Set (Irr G)
  original : series t=Set.range chi
  inverse : series t⁻¹=series t
  galoisPower : ∀ tau l, ∃ n : ℕ, n.Coprime (orderOf t) ∧
    Irr.galoisConjugate brauer tau (chi l)∈series (t^n)
  actorPower : ∀ a l, ∃ n : ℕ, n.Coprime (orderOf t) ∧
    Irr.domainConjugate (action a) (chi l)∈series (t^n)

namespace SeriesInput
variable {T G A : Type} [Group T] [Group G] [Finite G] [Group A]
    (action : A →* MulAut G) (chi : Label → Irr G) (t : T)
    (D : SeriesInput action chi t)

theorem galois_series (horder : orderOf t=3)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (l : Label) :
    Irr.galoisConjugate D.brauer tau (chi l)∈Set.range chi := by
  obtain ⟨n,hn,hmem⟩ := D.galoisPower tau l
  rw [horder] at hn
  rw [← D.original]
  exact original_power_series D.series t horder D.inverse n hn _ hmem

include D in
theorem actor_series (horder : orderOf t=3) (a : A) (l : Label) :
    Irr.domainConjugate (action a) (chi l)∈Set.range chi := by
  obtain ⟨n,hn,hmem⟩ := D.actorPower a l
  rw [horder] at hn
  rw [← D.original]
  exact original_power_series D.series t horder D.inverse n hn _ hmem

include D in
theorem original_rational_invariant
    (q sign : ℤ) (hq : 2≤q) (hsign : sign=1 ∨ sign=-1)
    (hne : t≠1) (hperiod : t^(q^2+sign*q+1)=1)
    (hclass : t^q=t ∨ t^q=t⁻¹)
    (scale : ℚ) (hscale : scale≠0)
    (hdegree : ∀ l, ((chi l).degree : ℚ)=scale*(degree q sign l : ℚ)) :
    (∀ l, (chi l).field=⊥) ∧
      ∀ a l g, chi l (action a g)=chi l g := by
  have ho := (original_parameter_order_three q sign hsign t hne hperiod hclass).1
  refine ⟨?_,?_⟩
  · exact EvenDTrialityA2FieldsR44.upper_field_eq_bot q sign hq hsign chi scale hscale
      hdegree D.brauer (galois_series action chi t D ho)
  · exact full_actor_invariant q sign hq hsign chi scale hscale hdegree action
      (actor_series action chi t D ho)

end SeriesInput

/-- Exact ordinary lower data and original parameter/series sources, before
the order-three and upper-series deductions are made. -/
structure RawEvenSource {T A : Type} [Group T] [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal]
    (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H)) (t : T) where
  q : ℤ
  q_ge_two : 2≤q
  parameter_ne_one : t≠1
  parameter_period : t^(q^2+(1 : ℤ)*q+1)=1
  parameter_class : t^q=t ∨ t^q=t⁻¹
  scale : ℚ
  scale_ne_zero : scale≠0
  upperDegrees : ∀ l, ((chi l).degree : ℚ)=scale*(degree q 1 l : ℚ)
  lowerDegrees : ∀ l, ((theta l).degree : ℚ)=(1 : ℚ)*(degree q 1 l : ℚ)
  upperSeries : SeriesInput (conjugationAction N) chi t
  lowerBrauer : BrauerRealisationInput (N.subgroupOf H)
  lowerActorSeries : ∀ h l,
    Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) (theta l)∈Set.range theta
  eta : N.subgroupOf H →* ℂˣ
  parameterLine : T →* (N.subgroupOf H →* ℂˣ)
  parameterLine_injective : Function.Injective parameterLine
  eta_eq : eta=parameterLine t
  centralSeries : (N.subgroupOf H →* ℂˣ) → Set (Irr (N.subgroupOf H))
  originalSeries : centralSeries eta=Set.range theta
  disjointSeries : ∀ eta eta' beta, beta∈centralSeries eta → beta∈centralSeries eta' → eta=eta'
  lowerGaloisSeries : ∀ tau l, Irr.galoisConjugate lowerBrauer tau (theta l)∈
    centralSeries (LinearCharacterGalois.coefficient tau eta)
  rho : Label → Irr (N.subgroupOf H)
  theta_twist : ∀ l, theta l=(rho l).twist eta
  rho_rational : ∀ l, (rho l).field=⊥
  rhoDegrees : ∀ l, ((rho l).degree : ℚ)=(1 : ℚ)*(degree q 1 l : ℚ)
  rhoActorSeries : ∀ h l,
    Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) (rho l)∈Set.range rho

namespace RawEvenSource
variable {T A : Type} [Group T] [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal]
    (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H)) (t : T)
    (D : RawEvenSource N H chi theta t)

include D in
theorem parameter_order : orderOf t=3 :=
  (original_parameter_order_three D.q 1 (Or.inl rfl) t D.parameter_ne_one
    D.parameter_period D.parameter_class).1

theorem eta_order : orderOf D.eta=3 := by
  rw [D.eta_eq,orderOf_injective D.parameterLine D.parameterLine_injective]
  exact parameter_order N H chi theta t D

def toSource : TrialityA2EvenSourceR48.Source N H chi theta where
  q := D.q
  q_ge_two := D.q_ge_two
  scale := D.scale
  scale_ne_zero := D.scale_ne_zero
  upperDegrees := D.upperDegrees
  lowerDegrees := D.lowerDegrees
  upperBrauer := D.upperSeries.brauer
  lowerBrauer := D.lowerBrauer
  upperGaloisSeries := SeriesInput.galois_series (conjugationAction N) chi t D.upperSeries
    (parameter_order N H chi theta t D)
  upperActorSeries := SeriesInput.actor_series (conjugationAction N) chi t D.upperSeries
    (parameter_order N H chi theta t D)
  lowerActorSeries := D.lowerActorSeries
  eta := D.eta
  eta_order := eta_order N H chi theta t D
  centralSeries := D.centralSeries
  originalSeries := D.originalSeries
  disjointSeries := D.disjointSeries
  lowerGaloisSeries := D.lowerGaloisSeries
  rho := D.rho
  theta_twist := D.theta_twist
  rho_rational := D.rho_rational
  rhoDegrees := D.rhoDegrees
  rhoActorSeries := D.rhoActorSeries

end RawEvenSource
#check SeriesInput.original_rational_invariant
#check RawEvenSource.eta_order
#check RawEvenSource.toSource
end Feit.TrialityA2OriginalSeriesR49
