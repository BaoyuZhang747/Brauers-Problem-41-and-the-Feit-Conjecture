import Feit.E6TwistedOriginalRationalRangeR45
import Feit.E6InvolutionOriginalRestrictionR44
import Feit.E6SameUpperFullActorR44
import Feit.E6RationalBorelMatchedR44
import Feit.SubgroupActionRestrictionR8

/-! Twisted E6 involution Step 3: the SAME original rational range produces
the upper character, the GM central-twist rule produces its irreducible
S restriction, and the full natural action produces the full covering
character stabilizer. The actual Borel-by-cyclic-actors subgroup carries
the trivial lower character. No upper, field, actor-equivalence, lower
extension or matched-pair conclusion is assumed. The twenty-label census
and the precise geometric/Geck source applications remain separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6TwistedOriginalBorelMatchedR45
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open CyclicAutomorphismAmbient E6LiteralNormalRestrictionR44
open CentralInflationGeometryR11 CentralInflationTransportR34

variable {G : Type} {J : Type*} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B] (phi : MulAut G) (phiB : MulAut B)
  (hB : ∀ b : B, phi (b : G) = (phiB b : G))
  (theta : B → ℚ) (htheta : ∀ b, theta (phiB b) = theta b)
  (carter : Module.Basis J ℚ (IntertwiningMap
    (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta))))
  (representative : J → G) (scale : J → ℚ)
  (hfixed : ∀ j, phi (representative j) = representative j)
  (hoperator : ∀ j, (carter j).toLinearMap = scale j •
    sandwichOperator (weightedAverage B theta)
      (MonoidAlgebra.single (representative j) (1 : ℚ)))
  (u : IntertwiningMap (originalRepresentation (weightedAverage B theta))
    (originalRepresentation (weightedAverage B theta)))

attribute [local instance] E6TwistedOriginalRationalRangeR45.rangeAddCommGroup
  E6TwistedOriginalRationalRangeR45.rangeFiniteDimensional

variable (hGeck : Representation.IsIrreducible
    (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
      (G := G) (M := E6TwistedOriginalRationalRangeR45.Range B theta u)
      u.range.toRepresentation))
  (chi : OrdinaryIrreducibleCharacter G)
  (hchi : ∀ g, (IntegralReduction.baseChange (O := ℚ) (k := ℂ)
      (G := G) (M := E6TwistedOriginalRationalRangeR45.Range B theta u)
      u.range.toRepresentation).character g = chi.character g)

variable {H : Type} [Group H] (S : Subgroup G) [S.Normal]
  [IsMulCommutative (G ⧸ S)] (s : H) (hs : orderOf s = 2)
  (series : H → Set (Irr G))
  (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
  (z : (G ⧸ S →* ℂˣ) → H)
  (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
  (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center H)
  (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
    c.twist (ell.comp (QuotientGroup.mk' S)) ∈ series (s * z ell))
  (hmember : Irr.ofOrdinary chi ∈ series s)

include hB htheta hfixed hoperator hGeck hchi hs hpartition hz hcentral htwist hmember in
theorem original_twisted_rational_matched
    (hcover : ∀ g : G, ∃ x ∈ S, ∃ b ∈ B, x * b = g)
    (hproper : S ⊓ B < S)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
      g * SemidirectProduct.inl (x : G) * g⁻¹)
    (lift : Ambient phi →* MulAut N)
    (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi.character (pi n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hSub : ∀ U : Subgroup (Ambient phi), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  classical
  obtain ⟨Xi, hQ, hXi⟩ :=
    E6TwistedOriginalRationalRangeR45.exists_original_rational_extension
      B phi phiB hB theta htheta carter representative scale hfixed hoperator u
      hGeck chi hchi
  obtain ⟨rho, hrho⟩ := E6InvolutionOriginalRestrictionR44.actual_restriction
    S s hs series hpartition z hz hcentral htwist hmember
  let a := (Subgroup.zpowers phi).subtype
  let X := Irr.ofOrdinary Xi
  have hXrho (x : S) : X (SemidirectProduct.inl (x : G)) = rho.character x :=
    (hXi x).trans (congrFun hrho x).symm
  let i : S →* Ambient phi := SemidirectProduct.inl.comp S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hrange : i.range = embedded a S := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact Subgroup.mem_map.mpr ⟨v, v.property, rfl⟩
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hx
      exact ⟨⟨v, hv⟩, rfl⟩
  have hinflate (n : N) : chiN.character n = rho.character (pi n) :=
    (hchiN n).trans (congrFun hrho (pi n)).symm
  have hC (n : N) : MulAut.conj n ∈ chiN.automorphismStabilizer :=
    chiN.inner_le_automorphismStabilizer ⟨n, rfl⟩
  obtain ⟨e, he, hSi, hinner⟩ := E6SameUpperFullActorR44.exists_full_actor
    pi hpi hker chiN rho hinflate i hi j hj hjsurj hconj lift hlift X hXrho hC
  have hS : (embedded a S).map e.toMonoidHom =
      innerSubgroup chiN.automorphismStabilizer hC := by
    rw [← hrange]
    exact hSi
  letI : (embedded a S).Normal := by
    apply Subgroup.Normal.of_map_injective (φ := e.toMonoidHom) e.injective
    rw [hS]
    infer_instance
  have hgen : phi ∈ SubgroupActionRestrictionR8.preserves
      (MonoidHom.id (MulAut G)) B :=
    SubgroupActionRestrictionR8.mem_of_square (MonoidHom.id (MulAut G)) B
      phi phiB (fun b => (hB b).symm)
  have hcycles : Subgroup.zpowers phi ≤ SubgroupActionRestrictionR8.preserves
      (MonoidHom.id (MulAut G)) B := Subgroup.zpowers_le.mpr hgen
  have hstable : ∀ o b, b ∈ B → a o b ∈ B := by
    intro o b hb
    exact (hcycles o.property b).mpr hb
  have hinnerX (n : N) : X (e.symm (innerMap chiN.automorphismStabilizer hC n)) =
      chiN.character n := by
    rw [hinner]
    exact (hXrho (pi n)).trans (hinflate n).symm
  exact E6RationalBorelMatchedR44.same_upper_matched a S B hstable hcover hproper
    X rho hXrho (by change Xi.field ≤ ⊥; exact hQ.le)
    chiN.automorphismStabilizer hC e hS chiN hinnerX hA hCC hSub hCSub

end Feit.E6TwistedOriginalBorelMatchedR45
