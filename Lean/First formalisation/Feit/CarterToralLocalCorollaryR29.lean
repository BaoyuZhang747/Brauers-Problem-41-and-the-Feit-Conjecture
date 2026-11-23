import Feit.CarterLocalPhaseTransferR29
import Feit.CyclicLeviToralLocalExtensionR29
import Feit.SameRootLocalFieldAttachmentR29
import Feit.OriginalHarishChandraFrobeniusRootInputR29

/-! The original toral branch of Corollary 4.13.
The same prescribed complex root is used at each actual coefficient place.
The place-indexed theorem has one upper extension per place, before every local
coefficient automorphism. In the manuscript application, the index is the actual
family of finite places of residue characteristic different from p, and the
displayed fields and embeddings are its actual compatible local systems.
The independent UG/omega input retains its authentic original unipotent-family
and toral source-root interpretation; no extension or return is supplied by it. -/
noncomputable section
namespace Feit.CarterToralLocalCorollaryR29

open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "NormalInd" => Representation.ind (Subgroup.subtype (C.parabolic b J))
  (standardInflated C (geo) J hJ rho)
local notation "NL" => Subgroup.subgroupOf (lower F.phi (C.levi J))
  (carrier F.phi (C.levi J) 1)
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk d rho hirr)
    (MulEquiv.symm (lowerEquiv F.phi (C.levi J) 1)))
local notation "proj" => (SemidirectProduct.rightHom : Ambient F.phi →* Subgroup.zpowers F.phi)

variable (chi : Irr G)
  (hocc : Feit.characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
        J hJ rho)).character (chi : G → ℂ) ≠ 0)
  (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
  (K : IntermediateField ℚ ℂ)
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
  (f : ℕ) (horder : orderOf F.phi = f) (hf : 0 < f)
  (alpha : ℂ) (halpha : alpha ^ f = 1)
  (UG : Set (Irr G)) (omegaG : UG → ℂ)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input C
    (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
    UG omegaG 1)

set_option Elab.async false

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL
  hocc hlambda hlambdaK hchiK horder hf halpha hFrob in
/-- At one actual compatible local system, the original toral character has the
required extension and positive-ratio return, together with the moreover clause. -/
theorem exists_local
    {Kv Ω : Type*} [Field Kv] [Field Ω] [Algebra ℚ Kv] [Algebra ℚ Ω]
    [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
    (iK : K →ₐ[ℚ] Kv) (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j z = algebraMap Kv Ω (iK ⟨z, hz⟩)) :
    (∀ eta : Irr G,
      Feit.characterInnerProduct (NormalInd).character (eta : G → ℂ) ≠ 0 →
        ∃ hU : eta ∈ UG, omegaG ⟨eta, hU⟩ = 1) ∧
    ∃ t : cyclotomicClosureˣ, ((t : cyclotomicClosure) : ℂ) = alpha ∧
      ∃ Xhat : Irr (Ambient F.phi),
        (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
        ∀ sigma : Ω ≃ₐ[Kv] Ω, ∃ a : Subgroup.zpowers F.phi →* ℂˣ,
          Irr.galoisConjugate hAmbient (localRestriction j sigma) Xhat =
            Xhat.twist (a.comp (proj)) ∧
          j (LinearCharacterGalois.closure a (generatorAut F.phi) : cyclotomicClosure) =
            sigma (j (t : cyclotomicClosure)) / j (t : cyclotomicClosure) := by
  classical
  obtain ⟨t, ht, _, _⟩ := SameRootLocalFieldAttachmentR29.exists_same_root
    K iK j hcompat (1 : K) alpha f 1 hf Nat.zero_lt_one halpha (by simp)
  have htperiod : (t : cyclotomicClosure) ^ f = 1 := by
    apply Subtype.ext
    change (((t : cyclotomicClosure) ^ f : cyclotomicClosure) : ℂ) = 1
    rw [IntermediateField.coe_pow, ht, halpha]
  have htheta : ∀ n : NL, (theta) n = 1 := by
    intro n
    change sourceCharacter C J rho hirr ((lowerEquiv F.phi (C.levi J) 1).symm n) = 1
    exact hlambda _
  obtain ⟨X0, hX0⟩ := CyclicLeviToralLocalExtensionR29.exists_extension (Kv := Kv)
    j F.phi (C.levi J) (F.levi_map J) f horder t htperiod (theta) htheta hHL
  obtain ⟨Xhat, hres, hreturn⟩ := CarterLocalPhaseTransferR29.exists_upper
    C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
    F J hJ rho hirr hcusp hAmbient hHP hHL K iK j hcompat t chi hocc
    hlambdaK hchiK X0 hX0
  exact ⟨hFrob, t, ht, Xhat, hres, hreturn⟩

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL
  hocc hlambda hlambdaK hchiK horder hf halpha hFrob in
/-- The actual place family exposes the manuscript order: for every place,
choose an extension before all coefficient automorphisms at that place. -/
theorem exists_at_each_place
    {V : Type*} (Kv Ω : V → Type*) [∀ v, Field (Kv v)] [∀ v, Field (Ω v)]
    [∀ v, Algebra ℚ (Kv v)] [∀ v, Algebra ℚ (Ω v)]
    [∀ v, Algebra (Kv v) (Ω v)] [∀ v, IsScalarTower ℚ (Kv v) (Ω v)]
    (iK : ∀ v, K →ₐ[ℚ] Kv v) (j : ∀ v, cyclotomicClosure →ₐ[ℚ] Ω v)
    (hcompat : ∀ v (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j v z = algebraMap (Kv v) (Ω v) (iK v ⟨z, hz⟩)) :
    (∀ eta : Irr G,
      Feit.characterInnerProduct (NormalInd).character (eta : G → ℂ) ≠ 0 →
        ∃ hU : eta ∈ UG, omegaG ⟨eta, hU⟩ = 1) ∧
    ∀ v : V, ∃ t : cyclotomicClosureˣ, ((t : cyclotomicClosure) : ℂ) = alpha ∧
      ∃ Xhat : Irr (Ambient F.phi),
        (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
        ∀ sigma : Ω v ≃ₐ[Kv v] Ω v, ∃ a : Subgroup.zpowers F.phi →* ℂˣ,
          Irr.galoisConjugate hAmbient (localRestriction (j v) sigma) Xhat =
            Xhat.twist (a.comp (proj)) ∧
          j v (LinearCharacterGalois.closure a (generatorAut F.phi) : cyclotomicClosure) =
            sigma (j v (t : cyclotomicClosure)) / j v (t : cyclotomicClosure) := by
  refine ⟨hFrob, ?_⟩
  intro v
  exact (exists_local C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal
    hG1 hG2 F J hJ rho hirr hcusp hAmbient hHP hHL chi hocc hlambda K hlambdaK hchiK
    f horder hf alpha halpha UG omegaG hFrob (iK v) (j v) (hcompat v)).2

#check exists_local
#check exists_at_each_place

end Feit.CarterToralLocalCorollaryR29
