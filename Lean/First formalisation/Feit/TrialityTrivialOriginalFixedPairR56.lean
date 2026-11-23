import Feit.TrialityTrivialPinnedCellsR56
import Feit.TrialityTrivialInflatedCommutantR56
import Feit.CyclicLeviFixedPairR28
import Feit.TrialityLiteralToralSourceR55

/-! The prescribed Xi and chi fixed-pair conclusion for the literal trivial
Levi source. Actual full Bruhat coverage and original pinning are explicit;
source irreducibility is reused verbatim, full-End commutation and the
fixed-pair conclusion are derived. No Hecke presentation or fixed-pair outcome is assumed.
This does not populate the original group/pinning or prove the separate
nontrivial cuspidal source cases. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialOriginalFixedPairR56
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)

variable {A W Q : Type*} [Group A]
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
  (hBruhat : ∀ g : SkewFixedPoints.fixedSubgroup F, ∃ q : Q,
    ∃ hq : D.graphQ q = q, ∃ p r : P,
      g = (p : SkewFixedPoints.fixedSubgroup F) *
        representative D F sigma gamma f hF lift hprime hgraph q hq *
          (r : SkewFixedPoints.fixedSubgroup F))
  (Xi : Representation ℂ
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)
    (Fin 1 → ℂ))
  (hext : ∀ l : L, Xi
    (lowerHom (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 l) =
      Representation.trivial ℂ L (Fin 1 → ℂ) l)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (Representation.trivial ℂ L (Fin 1 → ℂ))
local notation "XiP" => CyclicLiftLeviInflationExplicitR25.inflation
  (phi) P L U hLP hUP hdis hfactor hP hL hU Xi
local notation "Induced" => Representation.ind (Subgroup.subtype (carrier (phi) P 1)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (carrier (phi) P 1)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced)
  (SemidirectProduct.inl : S →* Ambient (phi))
local notation "NormalInd" => Representation.ind P.subtype (Z)
local notation "Lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (Representation.trivial ℂ L (Fin 1 → ℂ)) (TrialityLiteralToralSourceR55.rho_irreducible L Unit.unit)
local notation "Lhat" => CyclicLeviCharacterLineR28.lowerCharacter
  (phi) L (Representation.trivial ℂ L (Fin 1 → ℂ)) (TrialityLiteralToralSourceR55.rho_irreducible L Unit.unit) Xi hext
local notation "proj" => (SemidirectProduct.rightHom : Ambient (phi) →* Subgroup.zpowers (phi))

include hBruhat in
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
  have hc (A : IntertwiningMap (Representation.coind P.subtype (Z))
      (Representation.coind P.subtype (Z))) :
      Commute (CyclicLeviFieldInductionR28.fieldUnit
        (phi) P L U hLP hUP hdis hfactor hP hL hU
        (Representation.trivial ℂ L (Fin 1 → ℂ)) Xi hext).val A.toLinearMap := by
    obtain ⟨rep, hcell, hfixed⟩ := TrialityTrivialPinnedCellsR56.fixed_representatives
      D F sigma gamma f hF hcomm hbij lift hprime hgraph P hBruhat
    exact TrialityTrivialInflatedCommutantR56.field_commutes
      (phi) P L U hLP hUP hdis hfactor hP hL hU Xi hext rep hcell hfixed A
  exact CyclicLeviFixedPairR28.exists_fixed_pair
    (phi) P L U hLP hUP hdis hfactor hP hL hU
    (Representation.trivial ℂ L (Fin 1 → ℂ)) (TrialityLiteralToralSourceR55.rho_irreducible L Unit.unit) Xi hext
    hc hAmbient chi hocc

end Feit.TrialityTrivialOriginalFixedPairR56
