import Feit.EvenDOriginalSchemeKernelPowerR50
import Feit.EvenDOriginalOrdinaryPreimageR48

/-! The SAME selected correction supplies the literal original raw geometry.
The kernel, its radical action, quotient generator, scheme power and normal
equations are constructed by the retained original APIs. Only the actual
scheme/radical/image/quotient and compact-support data remain primitive.
No selected character, contraction, comparison or matched result is input.
The top-actor subtype is normalized at the existing constructor boundary;
there is no new geometry interface or finite-point density argument. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalSchemeRawSourceR50
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8
open EvenDOriginalAmbientFibreR44 EvenDOriginalFibreRestrictionR43
open EvenDOriginalLeviKernelR45 EvenDOriginalLeviKernelIdentitiesR45
open EvenDOriginalLeviKernelFieldR45 EvenDOriginalFieldQuotientR46
open E6O8OriginalKernelCoordinatesR44

variable (k : Type) [Field k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {S B X : Type} [Group S] [Finite S] [Group B] [Finite B] [Group X]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
  (Gamma : Subgroup B) [Gamma.Normal] (chosen : B) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' Gamma chosen) = r + 1)
  (hspan : Gamma ⊔ Subgroup.zpowers chosen = ⊤)
  (l : M) (y : S) (e : S →* X) (he : Function.Injective e)
  (phi : MulAut S) (f : MulAut X)
  (hphi : ∀ v : S, e (phi v) = f (e v))
  (hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1)
  (sigma F : End G) (eta : X →* (base k ⟶ G.X))
  (heta : ∀ x : X, eta (f x) = GroupSchemeFixedPointActionR8.pointEnd k sigma (eta x))
  (hetaInjective : Function.Injective eta)
  (hbase : sigma ^ (r + 1) = F)
  (hfixed : ∀ v : S, GroupSchemeFixedPointActionR8.pointEnd k F (eta (e v)) = eta (e v))
  (hactor : a chosen = MulAut.conj ((l : S) * y) * phi)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
  (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S),
    eta (e s) ≫ (graph g).hom.hom.hom = eta (e (a g.val s)))

local instance ambientFinite : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

local notation "N0" => normal a
local notation "L0" => lower a M b hab
local notation "K0" => kernel a Gamma L0
local notation "points" => eta.comp e
local notation "psi0" => GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma
local notation "Kact" => EvenDOriginalLeviKernelR45.action a M b hab Gamma k G points graph hpoint
local notation "lift0" => fieldLift a M b hab chosen

include horder he phi f hphi hnorm heta hetaInjective hbase hfixed hactor houter in
/-- The selected original correction derives all three equations before
the geometric constructor is applied. Keeping this proof opaque avoids
re-elaborating its finite-to-scheme transport in the structural assembly. -/
theorem original_corrected_equations :
    (∀ s : S, points s ≫ (psi0).hom.hom = points (a chosen s)) ∧
    (psi0 ^ (r + 1) = F ≫ (Kact (powerElement K0 lift0)).hom) ∧
    (∀ n : N0, normalPoints a k G points n ≫ (psi0).hom.hom =
      normalPoints a k G points (SkewLeviFiberProduct.action N0 L0 lift0 n)) := by
  obtain ⟨_, _, hpower, hnormal⟩ :=
    EvenDOriginalSchemeKernelPowerR50.original_corrected_kernel_power k G
      a M b hab Gamma chosen r horder l y e he phi f hphi hnorm
      sigma F eta heta hetaInjective hbase hfixed hactor houter graph hpoint
  have hfield : ∀ s : S, points s ≫ (psi0).hom.hom = points (a chosen s) := by
    intro s
    have hs := hnormal ((normalEquiv a) s)
    change points s ≫ (psi0).hom.hom =
      points ((SemidirectProduct.inr chosen * SemidirectProduct.inl s *
        (SemidirectProduct.inr chosen)⁻¹ : S ⋊[a] B).left) at hs
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.inv_left, inv_one, map_one, mul_one, one_mul] using hs
  exact ⟨hfield, hpower, hnormal⟩

section Assemble
variable (psi : End G)
variable (hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ psi = psi ≫ (graph (conjugationAction Gamma chosen g)).hom)
  (U J : Grp (Over (Spec (CommRingCat.of k)))) (i : U ⟶ G) [Mono i]
  (leviRadical : M → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i := i) (points m.val) (leviRadical m).hom)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (j : J ⟶ product G (r + 1))
  (hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left)
  [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType (product G (r + 1)).X.hom)
  (hqc : QuasiCompact (product G (r + 1)).X.hom)
  (haff : IsAffine (product G (r + 1)).X.left)
  (hred : IsReduced (product G (r + 1)).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
  (T : QuotientData k (product G (r + 1)) J j)
  (step : product U (r + 1) ⟶ J)
  (hstep : productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
  (p : ℕ) [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
  (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)

/-- Structural constructor with the represented endomorphism held opaque.
The same field, power and normal equations are arguments only to this
internal assembly; the public original source derives all three below. -/
def original_raw_source_from_equations
    (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (points m.val) (leviRadical m).hom)
    (hstep : productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi (r + 1) = step ≫ j)
    (hImage : (productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
    (hfield : ∀ s : S, points s ≫ psi.hom.hom = points (a chosen s))
    (hpower : psi ^ (r + 1) = F ≫ (Kact (powerElement K0 lift0)).hom)
    (hnormal : ∀ n : N0, normalPoints a k G points n ≫ psi.hom.hom =
      normalPoints a k G points (SkewLeviFiberProduct.action N0 L0 lift0 n)) :
    EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤ := by
  have make := @EvenDOriginalOrdinaryPreimageR48.RawSource.mk
    (S ⋊[a] B) inferInstance inferInstance N0 L0 inferInstance (⊤)
  have hLower : lowerActor N0 L0 (⊤ : Subgroup ((S ⋊[a] B) ⧸ N0)) = L0 := by
    simp only [lowerActor, Subgroup.comap_top, inf_top_eq]
  rw [hLower] at make
  exact @make k inferInstance inferInstance U G J i K0 inferInstance lift0 Kact
    (radicalAction a M b hab Gamma k G points graph hpoint i
      leviRadical graphRadical hLevi hGraph)
    (original_radical_square a M b hab Gamma k G points graph hpoint i
      leviRadical graphRadical hLevi hGraph)
    r ((original_field_order a M b hab Gamma chosen).trans horder)
    (original_field_generator a M b hab Gamma chosen hspan) psi
    (original_field_covariance a M b hab Gamma k G points graph hpoint chosen
      psi hfield hgraphField) j hi hj hft hqc haff hred hQuotient hOrbit Q T
    step hstep hImage (normalPoints a k G points) F
    (fun n => hfixed ((normalEquiv a).symm n)) hpower
    (original_normal_covariance a M b hab Gamma k G points graph hpoint)
    hnormal (normal_intersection_le_kernel a M b hab Gamma)
    (original_intersection_inner a M b hab Gamma k G points graph hpoint)
    p inferInstance hp C hInt ell

end Assemble

variable (hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ psi0 = psi0 ≫ (graph (conjugationAction Gamma chosen g)).hom)
  (U J : Grp (Over (Spec (CommRingCat.of k)))) (i : U ⟶ G) [Mono i]
  (leviRadical : M → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i := i) (points m.val) (leviRadical m).hom)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (j : J ⟶ product G (r + 1))
  (hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left)
  [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType (product G (r + 1)).X.hom)
  (hqc : QuasiCompact (product G (r + 1)).X.hom)
  (haff : IsAffine (product G (r + 1)).X.left)
  (hred : IsReduced (product G (r + 1)).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
  (T : QuotientData k (product G (r + 1)) J j)
  (step : product U (r + 1) ⟶ J)
  (hstep : productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi0 (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi0 (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
  (p : ℕ) [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
  (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)

attribute [local irreducible] GroupSchemeInnerEndR12.innerEnd

/-- SAME original source; the selected correction still derives the
field, scheme-power and normal equations before structural assembly. -/
def original_raw_source
    (hgraphField : ∀ g : Gamma,
      (graph g).hom ≫
          (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) =
        (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) ≫
          (graph (conjugationAction Gamma chosen g)).hom)
    (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (points m.val) (leviRadical m).hom)
    (hstep : productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi0 (r + 1) = step ≫ j)
    (hImage : (productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi0 (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
    :
    EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤ := by
  obtain ⟨hfield, hpower, hnormal⟩ :=
    original_corrected_equations k G a M b hab Gamma chosen r horder
      l y e he phi f hphi hnorm sigma F eta heta hetaInjective hbase hfixed
      hactor houter graph hpoint
  have assemble (psi : End G)
      (hg : ∀ g : Gamma,
        (graph g).hom ≫ psi = psi ≫ (graph (conjugationAction Gamma chosen g)).hom)
      (hs : productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi (r + 1) = step ≫ j)
      (hI : (productMap i (r + 1) ≫ skewEnd G (Kact (powerElement K0 lift0)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
      (hf : ∀ s : S, points s ≫ psi.hom.hom = points (a chosen s))
      (hpw : psi ^ (r + 1) = F ≫ (Kact (powerElement K0 lift0)).hom)
      (hn : ∀ n : N0, normalPoints a k G points n ≫ psi.hom.hom =
        normalPoints a k G points (SkewLeviFiberProduct.action N0 L0 lift0 n)) :
      EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤ := by
    exact @original_raw_source_from_equations k inferInstance inferInstance G
      S B X inferInstance inferInstance inferInstance inferInstance inferInstance
      a M b hab Gamma inferInstance chosen r horder hspan e F eta hfixed graph hpoint
      psi hg U J i inferInstance leviRadical graphRadical hGraph
      j hi hj hft hqc haff hred hQuotient hOrbit Q T step
      p inferInstance hp C hInt ell hLevi hs hI hf hpw hn
  trace "EVEND_RAW_V19_BEFORE_CONCRETE_REFINEMENT"
  refine assemble psi0 ?_ ?_ ?_ ?_ ?_ ?_
  · trace "EVEND_RAW_V19_EQUATION_1_hgraphField"
    exact hgraphField
  · trace "EVEND_RAW_V19_EQUATION_2_hstep"
    exact hstep
  · trace "EVEND_RAW_V19_EQUATION_3_hImage"
    exact hImage
  · trace "EVEND_RAW_V19_EQUATION_4_hfield"
    exact hfield
  · trace "EVEND_RAW_V19_EQUATION_5_hpower"
    exact hpower
  · trace "EVEND_RAW_V19_EQUATION_6_hnormal"
    exact hnormal

set_option pp.maxSteps 20000 in
#check original_corrected_equations
set_option pp.maxSteps 20000 in
#check original_raw_source_from_equations
set_option pp.maxSteps 20000 in
#check original_raw_source
end Feit.EvenDOriginalSchemeRawSourceR50
