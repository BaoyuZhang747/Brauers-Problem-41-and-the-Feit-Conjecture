import Feit.E6AmbientCommutantR44
import Feit.OrdinaryCoordinates
import Feit.FiniteCyclotomicRealisation
import Feit.WreathTensorIrreducibility

/-! Twisted E6 Step 3 on the literal rational principal space. The actual
Carter commutant basis and fixed original representatives construct the
cyclic extension on the SAME selected rational range. The Geck input is
absolute irreducibility of that normal-group range, not irreducibility or
existence of an extension. Its original constituent trace is retained.
The original 20-label census, pinned representative interpretation, exact
actor order 2f, S restriction and lower/full-cover application remain separate.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.E6TwistedOriginalRationalRangeR45
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open CyclicAutomorphismAmbient

variable {G J : Type*} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B] (phi : MulAut G) (phiB : MulAut B)
  (hB : ∀ b : B, phi (b : G) = (phiB b : G))
  (theta : B → ℚ) (htheta : ∀ b, theta (phiB b) = theta b)

local notation "e0" => weightedAverage B theta
local notation "R0" => originalRepresentation e0

variable (carter : Module.Basis J ℚ (IntertwiningMap
    (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta))))
  (representative : J → G) (scale : J → ℚ)
  (hfixed : ∀ j, phi (representative j) = representative j)
  (hoperator : ∀ j, (carter j).toLinearMap = scale j •
    sandwichOperator (weightedAverage B theta)
      (MonoidAlgebra.single (representative j) (1 : ℚ)))
  (u : IntertwiningMap (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta)))

abbrev Range := LinearMap.range u.toLinearMap

local instance rangeAddCommGroup : AddCommGroup (Range B theta u) := by
  letI : AddCommGroup (PrincipalSpace (K := ℚ) (weightedAverage B theta)) :=
    Submodule.addCommGroup (R := ℚ) (M := MonoidAlgebra ℚ G) _
  exact Submodule.addCommGroup (R := ℚ)
    (M := PrincipalSpace (K := ℚ) (weightedAverage B theta)) _

local instance rangeFiniteDimensional : FiniteDimensional ℚ (Range B theta u) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let emb : Range B theta u →ₗ[ℚ] MonoidAlgebra ℚ G :=
    { toFun := fun x => x.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective emb (by
    intro x y h
    apply Subtype.ext
    exact Subtype.ext h)

/-- Actual rational representation using the original ambient permutation. -/
def rationalExtension : Representation ℚ (Ambient phi) (Range B theta u) :=
  E6AmbientCommutantR44.extension B phi phiB hB theta htheta
    carter representative scale hfixed hoperator u

local notation "T0" => rationalExtension B phi phiB hB theta htheta
  carter representative scale hfixed hoperator u

theorem rationalExtension_restrict :
    (T0).comp (SemidirectProduct.inl : G →* Ambient phi) = u.range.toRepresentation := by
  apply MonoidHom.ext
  intro g
  exact E6AmbientCommutantR44.extension_inl B phi phiB hB theta htheta
    carter representative scale hfixed hoperator u g

def complexExtension : Representation ℂ (Ambient phi) (ℂ ⊗[ℚ] Range B theta u) :=
  IntegralReduction.baseChange (O := ℚ) (k := ℂ)
    (G := Ambient phi) (M := Range B theta u) T0

local notation "TC" => complexExtension B phi phiB hB theta htheta
  carter representative scale hfixed hoperator u

theorem complexExtension_restrict :
    (TC).comp (SemidirectProduct.inl : G →* Ambient phi) =
      IntegralReduction.baseChange (O := ℚ) (k := ℂ)
        (G := G) (M := Range B theta u) u.range.toRepresentation := by
  change (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
    (G := Ambient phi) (M := Range B theta u) T0).comp _ = _
  rw [← IntegralReduction.baseChange_comp, rationalExtension_restrict]

variable (hGeck : Representation.IsIrreducible
  (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
        (G := G) (M := Range B theta u) u.range.toRepresentation))

include hGeck in
/-- Derive irreducibility of the constructed extension from its restriction. -/
theorem complexExtension_irreducible : Representation.IsIrreducible TC := by
  letI : Representation.IsIrreducible
      ((TC).comp (SemidirectProduct.inl : G →* Ambient phi)) :=
    (complexExtension_restrict B phi phiB hB theta htheta
      carter representative scale hfixed hoperator u).symm ▸ hGeck
  exact WreathTensor.irreducible_of_comp TC (SemidirectProduct.inl : G →* Ambient phi)

def character : OrdinaryIrreducibleCharacter (Ambient phi) :=
  OrdinaryIrreducibleCharacter.ofRepresentation TC
    (complexExtension_irreducible B phi phiB hB theta htheta
      carter representative scale hfixed hoperator u hGeck)

local notation "Xi" => character B phi phiB hB theta htheta
  carter representative scale hfixed hoperator u hGeck

theorem character_value (a : Ambient phi) :
    (Xi).character a = algebraMap ℚ ℂ ((T0).character a) :=
  (congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character TC
    (complexExtension_irreducible B phi phiB hB theta htheta
      carter representative scale hfixed hoperator u hGeck)) a).trans
    (LinearMap.trace_baseChange (T0 a) ℂ)

theorem character_field : (Xi).field = ⊥ := by
  apply bot_unique
  apply characterField_le_iff.mpr
  intro a
  rw [character_value]
  exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _

variable (chi : OrdinaryIrreducibleCharacter G)
  (hchi : ∀ g, (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
    (G := G) (M := Range B theta u) u.range.toRepresentation).character g = chi.character g)

include hchi in
/-- The same original constituent, not an independently selected model. -/
theorem character_inl (g : G) : (Xi).character (SemidirectProduct.inl g) = chi.character g := by
  have h := congrArg (fun R : Representation ℂ G (ℂ ⊗[ℚ] Range B theta u) =>
      R.character g)
    (complexExtension_restrict B phi phiB hB theta htheta
      carter representative scale hfixed hoperator u)
  exact (congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character TC
    (complexExtension_irreducible B phi phiB hB theta htheta
      carter representative scale hfixed hoperator u hGeck))
        (SemidirectProduct.inl g)).trans (h.trans (hchi g))

include hchi hGeck phi phiB hB htheta carter representative scale hfixed hoperator in
theorem exists_original_rational_extension :
    ∃ X : OrdinaryIrreducibleCharacter (Ambient phi),
      X.field = ⊥ ∧ ∀ g, X.character (SemidirectProduct.inl g) = chi.character g := by
  exact ⟨Xi, character_field B phi phiB hB theta htheta
    carter representative scale hfixed hoperator u hGeck,
    character_inl B phi phiB hB theta htheta
      carter representative scale hfixed hoperator u hGeck chi hchi⟩

end Feit.E6TwistedOriginalRationalRangeR45
