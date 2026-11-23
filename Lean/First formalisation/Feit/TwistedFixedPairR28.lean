import Feit.TwistedFixedPointCommutantR28
import Feit.CyclicLeviFixedPairR28

/-! Lemma 4.12 on the original F-fixed carrier. The source family is an
explicit cited input: its external interpretation is the complete family of
unipotent cuspidal representations of the actual F-fixed Levi. Neither the
family nor its uniform support presentation depends on a prescribed Xi,
constituent chi, coefficient automorphism, or desired extension. The source
does not assert that an arbitrary abstract group is an algebraic group.
The original pinning, prime-field section, Coxeter minimum and full support
presentation have the separate E1/E2/U provenance recorded in the report. -/
noncomputable section
namespace Feit.TwistedFixedPairR28
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)

/-- Uniform cited input on the exact original fixed-point group and Levi.
The external U identification makes K the original unipotent cuspidal family;
no arbitrary predicate called unipotent or connected centre is introduced. -/
structure UnipotentCuspidalSupportSource
    {A W Q K : Type*} [Group A]
    (D : CosetMinimumSource W Q)
    (F sigma gamma : A →* A) (f : ℕ)
    (hF : ∀ x, F x = gamma (sigma^[f] x))
    (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
    (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
    [Fintype (SkewFixedPoints.fixedSubgroup F)]
    (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
    (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
      (p : SkewFixedPoints.fixedSubgroup F) = l * u)
    [(U.subgroupOf P).Normal]
    (dimension : K → ℕ)
    (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
    (I BIdx : K → Type*) (relativeCoset : ∀ k, I k → Q)
    (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i) where
  irreducible : ∀ k, IsIrreducible (rho k)
  support : ∀ k, SupportPresentation (BIdx := BIdx k) P
    (inflate P L U hLP hUP hdis hfactor (rho k))
    (fun i : I k => representative D F sigma gamma f hF lift hprime hgraph
      (relativeCoset k i) (hfixed k i))

variable {A W Q K : Type*} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
  (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
  (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
  (dimension : K → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : K → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : K)
  (Xi : Representation ℂ
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)
    (Fin (dimension k) → ℂ))
  (hext : ∀ l : L, Xi
    (lowerHom (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 l) = rho k l)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)
local notation "XiP" => CyclicLiftLeviInflationExplicitR25.inflation
  (phi) P L U hLP hUP hdis hfactor hP hL hU Xi
local notation "Induced" => Representation.ind (Subgroup.subtype (carrier (phi) P 1)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (carrier (phi) P 1)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced)
  (SemidirectProduct.inl : S →* Ambient (phi))
local notation "NormalInd" => Representation.ind P.subtype (Z)
local notation "Lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
local notation "Lhat" => CyclicLeviCharacterLineR28.lowerCharacter
  (phi) L (rho k) (source.irreducible k) Xi hext
local notation "proj" => (SemidirectProduct.rightHom : Ambient (phi) →* Subgroup.zpowers (phi))

set_option Elab.async false in
theorem fixed_pair (chi : Irr (SkewFixedPoints.fixedSubgroup F))
    (hocc : Feit.characterInnerProduct (NormalInd).character (chi : S → ℂ) ≠ 0) :
    ∃ (Xhat : Irr (Ambient (phi))) (Vchi : Subrepresentation (Induced)),
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers (phi), ∀ g, chi (a.val g) = chi g) ∧
      (∀ x : IndSpace, x ∈ Vchi.toSubmodule ↔
        (Representation.asModuleEquiv (NormalInduced)).symm x ∈
          isotypicComponent (MonoidAlgebra ℂ S) (Representation.asModule (NormalInduced))
            (Representation.asModule chi.realization.representation)) ∧
      (∀ a, Representation.character (k := ℂ) (V := Vchi.toSubmodule) Vchi.toRepresentation a =
        Feit.characterInnerProduct (NormalInd).character (chi : S → ℂ) * Xhat a) ∧
      ∀ coefficient : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (Lambda).field coefficient →
        FixesFieldInCyclotomicClosure chi.field coefficient →
        ∃ a : Subgroup.zpowers (phi) →* ℂˣ,
          (∀ h : carrier (phi) L 1, (coefficient ((Lhat).closureValue h) : ℂ) =
            (a (h : Ambient (phi)).right : ℂ) * (Lhat) h) ∧
          Irr.galoisConjugate hAmbient coefficient Xhat = Xhat.twist (a.comp (proj)) ∧
          ∀ a' : Subgroup.zpowers (phi) →* ℂˣ,
            (∀ h : carrier (phi) L 1, (coefficient ((Lhat).closureValue h) : ℂ) =
              (a' (h : Ambient (phi)).right : ℂ) * (Lhat) h) → a' = a := by
  have hc (a : IntertwiningMap (Representation.coind P.subtype (Z))
      (Representation.coind P.subtype (Z))) :
      Commute (CyclicLeviFieldInductionR28.fieldUnit
        (phi) P L U hLP hUP hdis hfactor hP hL hU (rho k) Xi hext).val a.toLinearMap := by
    exact TwistedFixedPointCommutantR28.fixed_point_commutes
      D F sigma gamma f hF hcomm hbij lift hprime hgraph P (Z)
      (relativeCoset k) (hfixed k) (source.support k) hP
      (LinearMap.GeneralLinearGroup.toLinearEquiv (sourceUnit (phi) L 1 Xi))
      (CyclicLeviFieldInductionR28.inflated_covariance
        (phi) P L U hLP hUP hdis hfactor hP hL hU (rho k) Xi hext) a
  exact CyclicLeviFixedPairR28.exists_fixed_pair
    (phi) P L U hLP hUP hdis hfactor hP hL hU (rho k) (source.irreducible k) Xi hext
    hc hAmbient chi hocc

#check Feit.TwistedFixedPairR28.fixed_pair

end Feit.TwistedFixedPairR28
