import Feit.EvenDTrialityA2FieldsR44

/-! Precise ordinary/series inputs for original triality T4 with even f.
The same eta0 of order3 and the same theta=eta0*rho are retained. Existing
three-label degree/series theorems derive upper rationality, the exact lower
Q(zeta3) field, and individual actor invariance. Rationality of the three
unipotent rho labels is the established published type-A2 input; no GL3
structure or cohomology is reconstructed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2EvenSourceR48
open EvenDTrialityA2InvarianceR44

variable {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
  (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H))

structure Source where
  q : ℤ
  q_ge_two : 2≤q
  scale : ℚ
  scale_ne_zero : scale≠0
  upperDegrees : ∀ l, ((chi l).degree : ℚ)=scale*(degree q 1 l : ℚ)
  lowerDegrees : ∀ l, ((theta l).degree : ℚ)=(1 : ℚ)*(degree q 1 l : ℚ)
  upperBrauer : BrauerRealisationInput N
  lowerBrauer : BrauerRealisationInput (N.subgroupOf H)
  upperGaloisSeries : ∀ tau l, Irr.galoisConjugate upperBrauer tau (chi l)∈Set.range chi
  upperActorSeries : ∀ a l, Irr.domainConjugate (conjugationAction N a) (chi l)∈Set.range chi
  lowerActorSeries : ∀ h l,
    Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) (theta l)∈Set.range theta
  eta : N.subgroupOf H →* ℂˣ
  eta_order : orderOf eta=3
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

namespace Source
variable (D : Source N H chi theta)
include D

theorem upper_rational (l : Label) : (chi l).field=⊥ :=
  EvenDTrialityA2FieldsR44.upper_field_eq_bot D.q 1 D.q_ge_two (Or.inl rfl)
    chi D.scale D.scale_ne_zero D.upperDegrees D.upperBrauer D.upperGaloisSeries l

theorem lower_third_field (l : Label) : (theta l).field=cyclotomicField 3 :=
  EvenDTrialityA2FieldsR44.lower_field_eq_third_cyclotomic D.q 1 D.q_ge_two (Or.inl rfl)
    theta 1 (by norm_num) D.lowerDegrees D.lowerBrauer D.eta D.centralSeries
    D.originalSeries D.disjointSeries D.lowerGaloisSeries D.eta_order l

theorem eta_values (l : Label) (t : N.subgroupOf H) : (D.eta t : ℂ)∈(theta l).field := by
  rw [EvenDTrialityA2FieldsR44.lower_field_eq_line D.q 1 D.q_ge_two (Or.inl rfl)
    theta 1 (by norm_num) D.lowerDegrees D.lowerBrauer D.eta D.centralSeries
    D.originalSeries D.disjointSeries D.lowerGaloisSeries l]
  simpa only [Irr.field, EvenDTrialityA2FieldsR44.line_apply] using
    mem_characterField (EvenDTrialityA2FieldsR44.line D.eta) t

theorem upper_invariant (a : A) (l : Label) (n : N) :
    chi l (conjugationAction N a n)=chi l n :=
  full_actor_invariant D.q 1 D.q_ge_two (Or.inl rfl) chi D.scale D.scale_ne_zero
    D.upperDegrees (conjugationAction N) D.upperActorSeries a l n

theorem lower_invariant (h : H) (l : Label) (t : N.subgroupOf H) :
    theta l (conjugationAction (N.subgroupOf H) h t)=theta l t :=
  full_actor_invariant D.q 1 D.q_ge_two (Or.inl rfl) theta 1 (by norm_num)
    D.lowerDegrees (conjugationAction (N.subgroupOf H)) D.lowerActorSeries h l t

theorem rho_invariant (h : H) (l : Label) (t : N.subgroupOf H) :
    D.rho l (conjugationAction (N.subgroupOf H) h t)=D.rho l t :=
  full_actor_invariant D.q 1 D.q_ge_two (Or.inl rfl) D.rho 1 (by norm_num)
    D.rhoDegrees (conjugationAction (N.subgroupOf H)) D.rhoActorSeries h l t

end Source
#check Source
#check Source.lower_third_field
#check Source.rho_invariant
end Feit.TrialityA2EvenSourceR48
