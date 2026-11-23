import Feit.ParabolicInflationCovarianceR13
import Feit.InvariantProjectiveOperators
import Feit.OrdinaryInductionPacketTotalR6

/-! The single original lower projective system on H acts on the Levi
N ∩ H inside N through the literal intersection equivalence. Its covariance
on both actual parabolic inflations is derived from that same system. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientCovarianceR13
open ParabolicLeviProjectionR13 OrdinaryInductionPacketTotalR6
open InvariantCharacterIntertwiners

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V]
  (H N : Subgroup A) [N.Normal]

local instance subgroupFintype (S : Subgroup A) : Fintype S := Fintype.ofFinite _

theorem conjugation_mem (h : H) (x : N) (hx : x ∈ H.subgroupOf N) :
    conjugationAction N (h : A) x ∈ H.subgroupOf N := by
  change (x : A) ∈ H at hx
  change (h : A) * (x : A) * (h : A)⁻¹ ∈ H
  exact H.mul_mem (H.mul_mem h.property hx) (H.inv_mem h.property)

theorem intersection_conjugation (h : H) (l : H.subgroupOf N) :
    intersectionEquiv H N
      (restrictMap (conjugationAction N (h : A)).toMonoidHom
        (H.subgroupOf N) (H.subgroupOf N) (conjugation_mem H N h) l) =
      conjugationAction (N.subgroupOf H) h (intersectionEquiv H N l) := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

def leviRepresentation (τ : Representation ℂ (N.subgroupOf H) V) :
    Representation ℂ (H.subgroupOf N) V :=
  τ.comp (intersectionEquiv H N).toMonoidHom

variable [FiniteDimensional ℂ V] [Nontrivial V]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (conjugationAction (N.subgroupOf H) h l) = τ.character l)

theorem lower_covariance (h : H) (l : H.subgroupOf N) (v : V) :
    (projective (N.subgroupOf H) τ hinv h : Module.End ℂ V)
        (leviRepresentation H N τ l v) =
      leviRepresentation H N τ
        (restrictMap (conjugationAction N (h : A)).toMonoidHom
          (H.subgroupOf N) (H.subgroupOf N) (conjugation_mem H N h) l)
        ((projective (N.subgroupOf H) τ hinv h : Module.End ℂ V) v) := by
  change (projective (N.subgroupOf H) τ hinv h : Module.End ℂ V)
      (τ (intersectionEquiv H N l) v) =
    τ (intersectionEquiv H N
      (restrictMap (conjugationAction N (h : A)).toMonoidHom
        (H.subgroupOf N) (H.subgroupOf N) (conjugation_mem H N h) l))
      ((projective (N.subgroupOf H) τ hinv h : Module.End ℂ V) v)
  rw [intersection_conjugation]
  have hc := projective_intertwines (N.subgroupOf H) τ hinv h (intersectionEquiv H N l)
  have hv := congrArg (fun z : (Module.End ℂ V)ˣ => (z : Module.End ℂ V) v) hc
  simpa only [Units.val_mul, Representation.asGroupHom_apply, Module.End.mul_apply] using hv

variable (P U P' U' : Subgroup N)
  (hLP : H.subgroupOf N ≤ P) (hUP : U ≤ P)
  (hdis : (H.subgroupOf N) ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  [(U.subgroupOf P).Normal]
  (hLP' : H.subgroupOf N ≤ P') (hUP' : U' ≤ P')
  (hdis' : (H.subgroupOf N) ⊓ U' = ⊥)
  (hfactor' : ∀ p : P', ∃ l : H.subgroupOf N, ∃ u : U', (p : N) = l * u)
  [(U'.subgroupOf P').Normal]

theorem projective_inflate_covariance (h : H)
    (hP : P.map (conjugationAction N (h : A)).toMonoidHom = P')
    (hU : ∀ x ∈ U, conjugationAction N (h : A) x ∈ U') (p : P) (v : V) :
    (projective (N.subgroupOf H) τ hinv h : Module.End ℂ V)
      (inflate P (H.subgroupOf N) U hLP hUP hdis hfactor
        (leviRepresentation H N τ) p v) =
      inflate P' (H.subgroupOf N) U' hLP' hUP' hdis' hfactor'
        (leviRepresentation H N τ)
        (CoinducedAutomorphismTransportR13.subgroupEquiv
          (conjugationAction N (h : A)) P P' hP p)
        ((projective (N.subgroupOf H) τ hinv h : Module.End ℂ V) v) := by
  exact ParabolicInflationCovarianceR13.inflate_automorphism_covariance
    P (H.subgroupOf N) U P' (H.subgroupOf N) U'
    hLP hUP hdis hfactor hLP' hUP' hdis' hfactor'
    (conjugationAction N (h : A)) hP (conjugation_mem H N h) hU
    (leviRepresentation H N τ) (leviRepresentation H N τ)
    (projective (N.subgroupOf H) τ hinv h : Module.End ℂ V)
    (lower_covariance H N τ hinv h) p v

end Feit.OriginalParabolicCoefficientCovarianceR13
