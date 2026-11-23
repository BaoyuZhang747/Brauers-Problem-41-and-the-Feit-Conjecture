import Feit.TwistedFixedPairR28
import Feit.CarterLocalPhaseTransferR29

/-! Transfer a proved local cuspidal extension through the original twisted
Harish--Chandra fixed-pair theorem. The same local character is placed on the
prescribed rho space before selecting one upper character. The original
signed-family caller must construct X0 and its response; neither is a cited
extension premise. No graph order or split FieldAction is imposed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.TwistedCuspidalLocalPhaseR36
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {A W Q Index : Type*} [Group A]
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
  (dimension : Index → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : Index → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : Index)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hHL : BrauerRealisationInput
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)
local notation "HL" => carrier (phi) L 1
local notation "NL" => Subgroup.subgroupOf (lower (phi) L) (carrier (phi) L 1)
local notation "lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk (dimension k) (rho k) (source.irreducible k))
    (MulEquiv.symm (lowerEquiv (phi) L 1)))
local notation "proj" => (SemidirectProduct.rightHom : Ambient (phi) →* Subgroup.zpowers (phi))

variable {Kv Omega : Type*} [Field Kv] [Field Omega]
  [Algebra ℚ Kv] [Algebra ℚ Omega] [Algebra Kv Omega] [IsScalarTower ℚ Kv Omega]
  (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Kv)
  (j : cyclotomicClosure →ₐ[ℚ] Omega)
  (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
    j z = algebraMap Kv Omega (iK ⟨z, hz⟩))
  (t : cyclotomicClosureˣ)

include hP hL hU hcompat in
theorem exists_upper
    (chi : Irr S)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (hlambdaK : (lambda).field ≤ K) (hchiK : chi.field ≤ K)
    (X0 : CharacterExtensions (NL) (theta))
    (hX0 : letI := lowerNormal (phi) L 1 hL (Subgroup.one_mem _)
      ∀ coefficient : Omega ≃ₐ[Kv] Omega, ∃ ell : (HL) ⧸ (NL) →* cyclotomicClosureˣ,
        (ell (QuotientGroup.mk' (NL) (CyclicLiftQuotientR14.generator (phi) L 1)) :
          cyclotomicClosure) = localRestriction j coefficient (t : cyclotomicClosure) /
            (t : cyclotomicClosure) ∧
        Irr.galoisConjugate hHL (localRestriction j coefficient) X0.val =
          X0.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine ell).comp
            (QuotientGroup.mk' (NL)))) :
    ∃ Xhat : Irr (Ambient (phi)),
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers (phi), ∀ g, chi (a.val g) = chi g) ∧
      ∀ coefficient : Omega ≃ₐ[Kv] Omega, ∃ a : Subgroup.zpowers (phi) →* ℂˣ,
        Irr.galoisConjugate hAmbient (localRestriction j coefficient) Xhat =
          Xhat.twist (a.comp (proj)) ∧
        j (LinearCharacterGalois.closure a (generatorAut (phi)) : cyclotomicClosure) =
          coefficient (j (t : cyclotomicClosure)) / j (t : cyclotomicClosure) := by
  classical
  letI := lowerNormal (phi) L 1 hL (Subgroup.one_mem _)
  obtain ⟨Xi, hext, hXi⟩ := CyclicLeviPrescribedCharacterR29.exists_representation
    (phi) L (rho k) (source.irreducible k) X0
  let Lhat : Irr (HL) := CyclicLeviCharacterLineR28.lowerCharacter
    (phi) L (rho k) (source.irreducible k) Xi hext
  have hLhat : Lhat = X0.val := by
    ext h
    exact congrFun hXi h
  obtain ⟨Xhat, Vchi, hres, hinvariant, hcomponent, hmultiple, hreturn⟩ :=
    TwistedFixedPairR28.fixed_pair
      D F sigma gamma f hF hcomm hbij lift hprime hgraph
      P L U hLP hUP hdis hfactor hP hL hU
      dimension rho I BIdx relativeCoset hfixed source k Xi hext hAmbient chi hocc
  refine ⟨Xhat, hres, hinvariant, ?_⟩
  intro coefficient
  have hfixLambda : FixesFieldInCyclotomicClosure (lambda).field
      (localRestriction j coefficient) := fun z hz =>
    LocalCyclotomicRestrictionR29.localRestriction_fixes K iK j hcompat coefficient z
      (hlambdaK hz)
  have hfixChi : FixesFieldInCyclotomicClosure chi.field
      (localRestriction j coefficient) := fun z hz =>
    LocalCyclotomicRestrictionR29.localRestriction_fixes K iK j hcompat coefficient z
      (hchiK hz)
  obtain ⟨ell, hell, hXell⟩ := hX0 coefficient
  let a0 := CyclicLeviPhaseLineTransportR29.line (phi) L hL ell
  have hLline (h : HL) : (localRestriction j coefficient (Lhat.closureValue h) : ℂ) =
      (a0 (h : Ambient (phi)).right : ℂ) * Lhat h := by
    rw [hLhat]
    exact CyclicLeviPhaseLineTransportR29.coefficient_return (phi) L hL
      X0.val hHL (localRestriction j coefficient) ell hXell h
  obtain ⟨a, haL, haX, huniq⟩ :=
    hreturn (localRestriction j coefficient) hfixLambda hfixChi
  have ha : a0 = a := huniq a0 hLline
  refine ⟨a0, ?_, ?_⟩
  · rw [ha]
    exact haX
  · have hgen : (a0 (generatorAut (phi)) : ℂ) =
        ((localRestriction j coefficient (t : cyclotomicClosure) /
          (t : cyclotomicClosure) : cyclotomicClosure) : ℂ) := by
      change (CyclicLeviPhaseLineTransportR29.line (phi) L hL ell
        (generatorAut (phi)) : ℂ) = _
      rw [CyclicLeviPhaseLineTransportR29.line_generator]
      exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) hell
    have hz : (LinearCharacterGalois.closure a0 (generatorAut (phi)) : cyclotomicClosure) =
        localRestriction j coefficient (t : cyclotomicClosure) / (t : cyclotomicClosure) := by
      apply Subtype.ext
      rw [LinearCharacterGalois.closure_coe]
      exact hgen
    rw [hz]
    exact LocalCyclotomicRestrictionR29.localRestriction_ratio j coefficient
      (t : cyclotomicClosure)

end Feit.TwistedCuspidalLocalPhaseR36
