import Feit.ComponentSourceCondition
import Feit.ComponentNormalizedCharacter
import Feit.ComponentNormalizationDescent

/-!
# Constructing the component source data from the original group

The preparation constructor starts with the actual perfect group and its
central simple-product quotient. It constructs the universal product cover,
the irreducible tensor factors, normalized transports, and the matched pair
supplied by the stated source condition on the actual nilpotent outer image.
The following lemmas prove the prescribed uniform trace and exact kernel.
This is the input assembly for the wreath/quotient construction; it does not
claim that the final matched pair for the original group has been assembled.
-/

noncomputable section

namespace Feit.ComponentMatchedAssembly

open ComponentWreathEmbedding PermutationWreathProduct

variable {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] {n : ℕ}
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x * y ≠ y * x)
  (φ : N →* (Fin n → S)) (hc : φ.ker ≤ Subgroup.center N)
  (A : Subgroup (MulAut N)) (θ : OrdinaryIrreducibleCharacter N) (i₀ : Fin n)

/-- The actual permutation action on the simple quotient, stated without
choosing any product-cover map. -/
def quotientPermutation (hφ : Function.Surjective φ) : A →* Equiv.Perm (Fin n) :=
  (SimpleProductAutomorphisms.permutationHom hna).comp
    ((CenterQuotientAutomorphisms.automorphismHom φ hφ
      (kernel_eq_center hna φ hφ hc)).comp A.subtype)

/-- These are constructed intermediate data, not an assumed matched pair
for the original group. The constructor below derives every field. -/
structure Preparation where
  cover : UniversalPerfectCentralCover (Fin n → T) N
  compatible : φ.comp cover.projection = UniversalProductCoordinates.productProjection C
  factors : Fin n → OrdinaryIrreducibleCharacter T
  factor_character : ∀ x, θ.character (cover.projection x) = tensorProductCharacter factors x
  transport : Fin n → A
  transport_base : transport i₀ = 1
  transport_coordinates : ∀ i,
    ComponentTensorNormalization.permutation C hna cover.projection φ hc compatible A.subtype
      (transport i) i₀ = i
  sourcePair : CyclotomicMatchedPairRealization T (factors i₀)
    (coordinateImage (restrictedWreath C hna cover.projection φ hc compatible A) i₀)

variable (hφ : Function.Surjective φ) [Group.IsPerfect N]
  (hA : ∀ x : N, MulAut.conj x ∈ A)
  [Group.IsNilpotent (A ⧸ innerSubgroup A)]
  (hθ : ∀ a : A, ∀ x, θ.character ((a : MulAut N) x) = θ.character x)
  (htrans : ∀ i, ∃ a : A, quotientPermutation hna φ hc A hφ a i₀ = i)

/-- The source preparation is derived from the given central quotient,
transitivity, character invariance and the actual source condition. In
particular, no product cover or tensor factorization is an input. -/
def prepare (hsource : CyclotomicSourceConditionOnCover C) :
    Preparation C hna φ hc A θ i₀ := by
  apply Classical.choice
  obtain ⟨U, hU⟩ := exists_component_universal_cover φ hφ hc (fun _ : Fin n => C)
  obtain ⟨χ, hχ⟩ := exists_fin_external_character_factors n (fun _ => T)
    (θ.pullback U.projection U.surjective)
  have hchars : ∀ x, θ.character (U.projection x) = tensorProductCharacter χ x :=
    fun x => congrFun hχ x
  let p := ComponentTensorNormalization.permutation C hna U.projection φ hc hU A.subtype
  have hp : p = quotientPermutation hna φ hc A hφ := by
    ext a i
    rfl
  have ht : ∀ i, ∃ a : A, p a i₀ = i := by
    rw [hp]
    exact htrans
  choose t ht using ht
  let t' : Fin n → A := fun i => if i = i₀ then 1 else t i
  have ht' : ∀ i, p (t' i) i₀ = i := by
    intro i
    by_cases hi : i = i₀
    · subst i
      simp [t']
    · simpa only [t', if_neg hi] using ht i
  exact ⟨{
    cover := U
    compatible := hU
    factors := χ
    factor_character := hchars
    transport := t'
    transport_base := by simp [t']
    transport_coordinates := ht'
    sourcePair := Classical.choice
      (source_realization C hna U.projection U.surjective φ hc hU A hA θ hθ χ hchars i₀ hsource)
  }⟩

end Feit.ComponentMatchedAssembly

namespace Feit.ComponentMatchedAssembly.Preparation

open ComponentWreathEmbedding PermutationWreathProduct

variable {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] {n : ℕ}
  {C : UniversalPerfectCentralCover T S} {hna : ∃ x y : S, x * y ≠ y * x}
  {φ : N →* (Fin n → S)} {hc : φ.ker ≤ Subgroup.center N}
  {A : Subgroup (MulAut N)} {θ : OrdinaryIrreducibleCharacter N} {i₀ : Fin n}
  (D : Preparation C hna φ hc A θ i₀)

abbrev baseCharacter : OrdinaryIrreducibleCharacter T := D.factors i₀

def coordinates : Fin n → MulAut T :=
  basepointComponentTransport
    (ComponentTensorNormalization.component C hna D.cover.projection φ hc D.compatible A.subtype)
    i₀ D.transport

omit [Finite T] in
/-- The normalization fixes the base coordinate exactly. -/
theorem coordinates_base : D.coordinates i₀ = 1 :=
  basepointComponentTransport_base
    (ComponentTensorNormalization.liftedAction C D.cover.projection D.cover.surjective
      φ hc D.compatible A.subtype)
    (ComponentTensorNormalization.permutation C hna D.cover.projection φ hc D.compatible A.subtype)
    (ComponentTensorNormalization.component C hna D.cover.projection φ hc D.compatible A.subtype)
    (ComponentTensorNormalization.coordinate_action C hna D.cover.projection D.cover.surjective
      φ hc D.compatible A.subtype) i₀ D.transport D.transport_base

variable (hθ : ∀ a : A, ∀ x, θ.character ((a : MulAut N) x) = θ.character x)

include hθ in
/-- All factors have the prescribed common trace in the constructed coordinates. -/
theorem factor_transport (i : Fin n) (t : T) :
    (D.factors i).character (D.coordinates i t) = D.baseCharacter.character t :=
  ComponentTensorNormalization.transported_factors_equal C hna D.cover.projection
    D.cover.surjective φ hc D.compatible A.subtype θ hθ D.factors D.factor_character
    i₀ D.transport D.transport_coordinates i t

include hθ in
theorem uniform_trace (x : Fin n → T) :
    θ.character (normalizedCover D.cover.projection D.coordinates x) =
      ∏ i, D.baseCharacter.character (x i) :=
  ComponentNormalizedCharacter.normalized_trace n D.cover.projection θ D.factors
    D.factor_character D.baseCharacter D.coordinates (D.factor_transport hθ) x

include hθ in
/-- Faithful central character gives the exact normalized scalar kernel. -/
theorem uniform_kernel (hfaithful : Function.Injective θ.centralCharacter) :
    (normalizedCover D.cover.projection D.coordinates).ker =
      (productCentralCharacter (fun _ : Fin n => T) (fun _ => D.baseCharacter)).ker.map
        (Subgroup.center (Fin n → T)).subtype :=
  ComponentNormalizedCharacter.normalized_kernel_eq n D.cover.projection D.cover.surjective
    D.cover.central_kernel θ D.factors D.factor_character D.baseCharacter D.coordinates
    (D.factor_transport hθ) hfaithful

omit [Finite T] in
/-- Every normalized component belongs to the exact source-pair action group. -/
theorem normalized_action_range :
    (normalizedHom (restrictedWreath C hna D.cover.projection φ hc D.compatible A)
      D.coordinates).range ≤
        coefficientSubgroup (coordinateImage
          (restrictedWreath C hna D.cover.projection φ hc D.compatible A) i₀) :=
  normalizedHom_range_le _ i₀ D.transport D.transport_coordinates

omit [Finite T] in
/-- The original prescribed action is recovered after the normalized quotient. -/
theorem quotient_action_image :
    (normalizedQuotientAction D.cover.projection D.cover.surjective A.subtype D.coordinates).range.map
      (MulAut.congr (normalizedQuotientEquiv D.cover.projection D.cover.surjective D.coordinates)).toMonoidHom =
        A :=
  normalized_quotient_action_image D.cover.projection D.cover.surjective A D.coordinates

end Feit.ComponentMatchedAssembly.Preparation
