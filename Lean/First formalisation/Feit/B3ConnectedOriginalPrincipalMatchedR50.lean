import Feit.B3ConnectedOriginalHeckeUpperR50
import Feit.E6RationalBorelMatchedR44

/-! The same original principal constituent gives the original Spin matched
relation. The rational upper is constructed by the actual three-average
Hecke consumer. The retained generic Borel theorem supplies the trivial
rational lower line, properness and cover from the literal base data.
S is the original spinor-kernel subgroup of SO7, not the top subgroup.
The original restriction, Spin projection square, natural actor equivalence,
and established Brauer inputs remain explicit. No upper or matched result,
lower character, or character-stabilizer equality is an input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalPrincipalMatchedR50
open Representation StandardMatrixProductCornerR2
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49 B3ConnectedOriginalPrincipalModelR50
open B3ConnectedOriginalHeckeDescentR50 CoxeterHeckePresentationR2
open HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

universe u
variable {G N : Type u} [Group G] [Fintype G] [Group N] [Finite N]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

variable (M : CoxeterMatrix (Fin 1 ⊕ Fin 2)) (q : ℚ)
  (hleft : ∀ i j : Fin 1, M (Sum.inl i) (Sum.inl j) = sourceBMatrix 1 i j)
  (hright : ∀ i j : Fin 2, M (Sum.inr i) (Sum.inr j) = sourceBMatrix 2 i j)
  (hcross : ∀ (i : Fin 1) (j : Fin 2), M (Sum.inl i) (Sum.inr j) = 2)
  (TK : (Fin 1 ⊕ Fin 2) → IntertwiningMap
    (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun _ => algebraMap K ℂ (algebraMap ℚ K q)) ≃ₐ[ℂ]
    IntertwiningMap (original B beta) (original B beta))
  (U : (Fin 1 ⊕ Fin 2) → Subgroup G)
  (representative : (Fin 1 ⊕ Fin 2) → G) (scale : (Fin 1 ⊕ Fin 2) → K)
  (hKoperator : ∀ i (f : fieldSpace B beta hbeta K),
    (TK i f).val = scale i • theta (K := K) (U i) (representative i) f.val)
  (hCoperator : ∀ i (f : Space B beta),
    (Phi (generator ℂ M (fun _ => algebraMap K ℂ (algebraMap ℚ K q)) i) f).val =
      algebraMap K ℂ (scale i) • theta (K := ℂ) (U i) (representative i) f.val)
  (phi : MulAut G) (hB : B.map phi.toMonoidHom = B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b) = beta b)
  (hU : ∀ i, (U i).map phi.toMonoidHom = U i)
  (hfixed : ∀ i, phi (representative i) = representative i)

open CyclicAutomorphismAmbient
open E6LiteralNormalRestrictionR44 (embedded)
open CentralInflationGeometryR11 (innerMap innerSubgroup)

include hleft hright hcross hKoperator hCoperator hB hline hU hfixed in
theorem original_principal_matched
    (hBasis : TypeBBasisInput.{0}) (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    (hq : 0 < q) (hK : K = ⊥)
    (chiD : OrdinaryIrreducibleCharacter G)
    (f : IntertwiningMap chiD.representation (original B beta)) (hf : f ≠ 0)
    (S : Subgroup G) [(embedded (Subgroup.zpowers phi).subtype S).Normal]
    (hBall : ∀ (o : Subgroup.zpowers phi) b, b ∈ B → o.val b ∈ B)
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g)
    (hproper : S ⊓ B < S)
    (rhoS : OrdinaryIrreducibleCharacter S)
    (hrestrict : ∀ s : S, chiD.character (s : G) = rhoS.character s)
    (C : Subgroup (MulAut N)) (hC : ∀ n : N, MulAut.conj n ∈ C)
    (e : Ambient phi ≃* C)
    (hS : (embedded (Subgroup.zpowers phi).subtype S).map e.toMonoidHom = innerSubgroup C hC)
    (project : N →* G)
    (hinner : ∀ n : N, e.symm (innerMap C hC n) = SemidirectProduct.inl (project n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hinflation : ∀ n : N, chiD.character (project n) = chiN.character n)
    (hA : BrauerRealisationInput (Ambient phi))
    (hCC : BrauerRealisationInput C)
    (hSub : ∀ T : Subgroup (Ambient phi), BrauerRealisationInput T)
    (hCSub : ∀ T : Subgroup C, BrauerRealisationInput T) :
    ∃ P : CyclotomicMatchedPairRealization N chiN C,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨X, hXfield, hX⟩ :=
    B3ConnectedOriginalHeckeUpperR50.original_principal_rational_upper
      B beta hbeta K M q hleft hright hcross TK Phi U representative scale
      hKoperator hCoperator phi hB hline hU hfixed hBasis hAbsolute hq hK chiD f hf
  have hXS (s : S) : Irr.ofOrdinary X (SemidirectProduct.inl (s : G)) = rhoS.character s :=
    (hX (s : G)).trans (hrestrict s)
  have hXF : (Irr.ofOrdinary X).field ≤ ⊥ := le_of_eq hXfield
  have hchi (n : N) : Irr.ofOrdinary X (e.symm (innerMap C hC n)) = chiN.character n := by
    change X.character (e.symm (innerMap C hC n)) = chiN.character n
    rw [hinner]
    exact (hX (project n)).trans (hinflation n)
  exact E6RationalBorelMatchedR44.same_upper_matched
    (Subgroup.zpowers phi).subtype S B hBall hcover hproper
    (Irr.ofOrdinary X) rhoS hXS hXF C hC e hS chiN hchi hA hCC hSub hCSub

set_option pp.maxSteps 20000 in
#check Feit.B3ConnectedOriginalPrincipalMatchedR50.original_principal_matched
end Feit.B3ConnectedOriginalPrincipalMatchedR50
