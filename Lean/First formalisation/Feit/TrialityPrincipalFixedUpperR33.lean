import Feit.TwistedFixedPairR28

/-! Principal-series upper extensions on the actual F-fixed carrier.
The selected source representation is literally trivial in one coordinate;
its cyclic extension is constructed as Representation.trivial on that SAME
space. The proved fixed-pair uniqueness forces the quotient line to be one.
No upper extension, common return, or commutant is a source assumption.
The published principal occurrence/rationality identification is separate. -/
noncomputable section
namespace Feit.TrialityPrincipalFixedUpperR33
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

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
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)

include source hP hL hU in
theorem exists_fixed_upper
    (hdim : dimension k = 1)
    (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
    (chi : Irr S) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0) :
    ∃ Xhat : Irr (Ambient (phi)),
      (∀ g : S, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers (phi), ∀ g, chi (a.val g) = chi g) ∧
      ∀ coefficient : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        Irr.galoisConjugate hAmbient coefficient Xhat = Xhat := by
  let Xi : Representation ℂ (carrier (phi) L 1) (Fin (dimension k) → ℂ) :=
    Representation.trivial ℂ _ _
  have hext : ∀ l : L, Xi (lowerHom (phi) L 1 l) = rho k l := by
    intro l
    rw [hrho]
    rfl
  let Lambda := CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
  let Lhat := CyclicLeviCharacterLineR28.lowerCharacter
    (phi) L (rho k) (source.irreducible k) Xi hext
  have hLambdaValue (l : L) : Lambda l = 1 := by
    change (rho k).character l = 1
    rw [hrho]
    simp [Representation.character, Representation.trivial, hdim]
  have hLhatValue (h : carrier (phi) L 1) : Lhat h = 1 := by
    change Xi.character h = 1
    simp [Xi, Representation.character, Representation.trivial, hdim]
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
    TwistedFixedPairR28.fixed_pair D F sigma gamma f hF hcomm hbij lift hprime hgraph
      P L U hLP hUP hdis hfactor hP hL hU dimension rho I BIdx relativeCoset hfixed
      source k Xi hext hAmbient chi hocc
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

end Feit.TrialityPrincipalFixedUpperR33
