import Feit.TrialityTrivialOriginalFixedPairR56

/-! Original principal upper using all-cell Bruhat and the actual trivial
Levi source, with no normalized Hecke presentation. The SAME trivial cyclic
extension and the retained fixed-pair line uniqueness force every coefficient
return to be trivial. Original occurrence and rationality remain explicit.
This is a new input-removal application of the proved fixed-pair construction. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityTrivialPrincipalUpperR56
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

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
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "rho0" => Representation.trivial ℂ L (Fin 1 → ℂ)
local notation "Z" => inflate P L U hLP hUP hdis hfactor rho0

include hBruhat hP hL hU in
theorem exists_fixed_upper
    (chi : Irr S) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0) :
    ∃ Xhat : Irr (Ambient (phi)),
      (∀ g : S, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers (phi), ∀ g, chi (a.val g) = chi g) ∧
      ∀ coefficient : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        Irr.galoisConjugate hAmbient coefficient Xhat = Xhat := by
  let Xi : Representation ℂ (carrier (phi) L 1) (Fin 1 → ℂ) :=
    Representation.trivial ℂ _ _
  have hext : ∀ l : L, Xi (lowerHom (phi) L 1 l) = rho0 l := by
    intro l
    rfl
  let Lambda := CyclicLeviCharacterLineR28.sourceCharacter L rho0 (TrialityLiteralToralSourceR55.rho_irreducible L PUnit.unit.{1})
  let Lhat := CyclicLeviCharacterLineR28.lowerCharacter
    (phi) L rho0 (TrialityLiteralToralSourceR55.rho_irreducible L PUnit.unit.{1}) Xi hext
  have hLambdaValue (l : L) : Lambda l = 1 := by
    change (rho0).character l = 1
    simp [Representation.character, Representation.trivial]
  have hLhatValue (h : carrier (phi) L 1) : Lhat h = 1 := by
    change Xi.character h = 1
    simp [Xi, Representation.character, Representation.trivial]
  have hLhatClosure (h : carrier (phi) L 1) : Lhat.closureValue h = 1 := by
    apply Subtype.ext
    simpa using (Irr.closureValue_coe Lhat h).trans (hLhatValue h)
  have hLambda : Lambda.field = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro l
    rw [hLambdaValue]
    exact one_mem _
  have hfixBot (coefficient : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
      FixesFieldInCyclotomicClosure ⊥ coefficient := by
    intro x hx
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
    have he : x = algebraMap ℚ cyclotomicClosure q := by
      apply Subtype.ext
      simpa using hq.symm
    rw [he, coefficient.commutes]
  obtain ⟨Xhat, Vchi, hX, hinv, _, _, hreturn⟩ :=
    TrialityTrivialOriginalFixedPairR56.fixed_pair D F sigma gamma f hF hcomm hbij lift hprime hgraph
      P L U hLP hUP hdis hfactor hP hL hU hBruhat Xi hext hAmbient chi hocc
  refine ⟨Xhat, hX, hinv, ?_⟩
  intro coefficient
  have hfixLambda : FixesFieldInCyclotomicClosure Lambda.field coefficient := by
    rw [hLambda]
    exact hfixBot coefficient
  have hfixChi : FixesFieldInCyclotomicClosure chi.field coefficient := by
    rw [hchi]
    exact hfixBot coefficient
  obtain ⟨a, _, hupper, huniqueness⟩ := hreturn coefficient hfixLambda hfixChi
  have ha : (1 : Subgroup.zpowers (phi) →* ℂˣ) = a := by
    apply huniqueness 1
    intro h
    change (coefficient (Lhat.closureValue h) : ℂ) =
      ((1 : Subgroup.zpowers (phi) →* ℂˣ) (h : Ambient (phi)).right : ℂ) * Lhat h
    rw [hLhatClosure, map_one, hLhatValue]
    simp
  rw [← ha] at hupper
  simpa only [MonoidHom.one_comp, Irr.twist_one] using hupper


end Feit.TrialityTrivialPrincipalUpperR56
