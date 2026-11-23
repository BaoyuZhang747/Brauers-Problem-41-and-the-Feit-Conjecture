import Feit.VaryingSkewLangReductionR8
import Feit.CompactSupportIsomorphismR8
import Feit.CompactSupportGeometryTransportHEqR10
import Feit.SpecialLinearPolynomialQuotientR8

/-! The actual varying-to-original Lang reduction transports the fixed
published compact support under its constructed N times M equivariance.
Both geometries use the SAME full intersections and quotient choices.
Only the registered support/isomorphism clauses remain explicit. There is
no constant-to-varying comparison or inverse Frobenius morphism here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option quotPrecheck false
namespace Feit.VaryingSkewLangCompactSupportR9
open AlgebraicHomogeneousQuotientStatementR8 AlgebraicSchemeActionR8
open HomogeneousQuotientTranslationsR8 ClassicalCompactSupportInterfaceR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
variable (k : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (Y C0 : Matrix.GeneralLinearGroup I L) (f : ℕ) (c : Bool) (v : Equiv.Perm I)
variable (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
local notation "G" => VaryingSkewSpecialLinearLangR8.ambient L I
local notation "Hs" => VaryingSkewSpecialLinearLangR8.radicals L I w b e r
local notation "J0" => VaryingSkewSpecialLinearLangR8.head L I w c v
local notation "ii" => VaryingSkewSpecialLinearLangR8.inclusions L I p w k b e Y C0 r
local notation "j0" => VaryingSkewSpecialLinearLangR8.headInclusion L I p w C0 f c v
local notation "hi" => (fun d : Fin (r+1)=>SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b e Y C0 d.val)
local notation "hj0" => SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w f c v 1 C0 1
local notation "hft" => SpecialLinearStrictAlgebraicR8.ambient_locallyOfFiniteType L I
local notation "hqc" => SpecialLinearStrictAlgebraicR8.ambient_quasiCompact L I
local notation "haff" => SpecialLinearStrictAlgebraicR8.ambient_isAffine L I
local notation "Frob" => VaryingSkewSpecialLinearLangR8.F L I p f c v
variable (sigma : Aut (VaryingSkewSpecialLinearLangR8.ambient L I))
variable (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^(r+1)=
  SpecialLinearPolynomialSchemeR8.word L I p f c v ≫ sigma.hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
local notation "Q" => VaryingSkewLangReductionR8.radicalQuotient L I p w k b e Y C0 r hQuotient
local notation "R0" => VaryingSkewLangReductionR8.headQuotient L I p w C0 f c v hQuotient
local notation "Tq" => HomogeneousQuotientSkewOrbitR8.factorQuotient L r G Hs J0 ii j0 hi hj0 hft hqc haff hQuotient
local notation "sF" => VaryingSkewLangReductionR8.originalStep L I p w k b e Y C0 f c v r
local notation "hF" => VaryingSkewLangReductionR8.original_square L I p w k b e Y C0 f c v r
local notation "O0" => HomogeneousQuotientSkewOrbitCoordinatesR8.initialOrbit L r G Hs J0 ii j0 hi hj0 hft hqc haff hQuotient Q R0
variable (i₀ : I) (hOrbit : ReducedOrbitImmersionInputR8.Statement L)

/-- Separated finite-type geometry on the exact original one-factor locus. -/
def originalGeometry : Geometry L where
  obj := VaryingSkewLangReductionR8.originalLocus L I p w k b e Y C0 f c v r hQuotient
  locallyOfFiniteType := HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType
    L (Q 0) R0 Frob sF hF O0 (Tq 0).quotient_locallyOfFiniteType
  quasiCompact := HomogeneousLangFiniteTypeR8.locus_quasiCompact
    L (Q 0) R0 Frob sF hF O0 (Tq 0).quotient_quasiCompact
  closedDiagonal := HomogeneousLangFiniteTypeR8.locus_closedDiagonal L (Q 0) R0 Frob sF hF O0 (by
    have he : HomogeneousQuotientOrbitR8.canonicalOrbit L (ii 0) j0 (hi 0) hj0
        hft hqc haff hQuotient (Q 0) R0=O0 :=
      HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq L (ii 0) j0 (Q 0) R0
        (hi 0) hj0 hft hqc haff hQuotient
    exact he ▸ HomogeneousQuotientOrbitR8.canonicalFactor L (ii 0) j0 (hi 0) hj0
      hft hqc haff hQuotient (Q 0) R0
      (SpecialLinearPolynomialQuotientR8.ambient_reduced L I i₀) hOrbit)

local notation "X" => VaryingSkewSpecialLinearLangR8.geometry L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit
local notation "X0" => originalGeometry L I p w k b e Y C0 f c v r hQuotient i₀ hOrbit
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)
local notation "red" => VaryingSkewLangReductionR8.reductionIso L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct
variable {N M : Type} [Group N] [Group M]
variable (a : N →* (base L ⟶ (VaryingSkewSpecialLinearLangR8.ambient L I).X)) (eta : M →* (base L ⟶ (VaryingSkewSpecialLinearLangR8.ambient L I).X))
variable (ha : ∀n,a n ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom=a n)
variable (heta : ∀m,eta m ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom=eta m)
variable (s : M → Aut (SpecialLinearSkewStrictFamilyR8.group L I w b e 0))
variable (hs : ∀m,Normalizes L (i:=SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b e Y C0 0)
  (eta m) (s m).hom)
local notation "av" => VaryingSkewSpecialLinearLangR8.action L I p w k b e Y C0 f c v r sigma hpower hQuotient a eta ha heta s hs
local notation "a0" => VaryingSkewLangReductionR8.originalAction L I p w k b e Y C0 f c v r hQuotient a eta ha heta s hs

include hpower hProduct in
 theorem reduction_conjugates (g : N × M) :
    (Aut.autMulEquivOfIso red) (av g)=a0 g := by
  apply Aut.ext
  change (red).inv ≫ (av g).hom ≫ (red).hom = (a0 g).hom
  rw [VaryingSkewLangReductionR8.reduction_equivariant L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct
    a eta ha heta s hs g,←Category.assoc,(red).inv_hom_id,Category.id_comp]

include hpower i₀ hOrbit in
private def geometrySourceAction : (N × M) →* Aut (X).obj := av
include i₀ hOrbit in
private def geometryTargetAction : (N × M) →* Aut (X0).obj := a0
include hpower hProduct i₀ hOrbit in
private def geometryReduction : (X).obj ≅ (X0).obj := red

local notation "ga" => geometrySourceAction L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs
local notation "gb" => geometryTargetAction L I p w k b e Y C0 f c v r hQuotient i₀ hOrbit a eta ha heta s hs
local notation "ge" => geometryReduction L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct

private def isoSource {D : Type*} [Category D] {U V : D} (_ : U ≅ V) : D := U
private def isoTarget {D : Type*} [Category D] {U V : D} (_ : U ≅ V) : D := V

private theorem transfer_square_heq {D : Type*} [Category D] {U V U' V' : D}
    (a₀ : U ⟶ U) (e₀ : U ⟶ V) (b₀ : V ⟶ V)
    (a₁ : U' ⟶ U') (e₁ : U' ⟶ V') (b₁ : V' ⟶ V')
    (hU : U=U') (hV : V=V')
    (ha : HEq a₀ a₁) (he : HEq e₀ e₁) (hb : HEq b₀ b₁)
    (h : a₁ ≫ e₁=e₁ ≫ b₁) : a₀ ≫ e₀=e₀ ≫ b₀ := by
  cases hU
  cases hV
  rw [eq_of_heq ha,eq_of_heq he,eq_of_heq hb]
  exact h

private theorem conjugates_of_square {D : Type*} [Category D] {U V : D}
    (e₀ : U ≅ V) (a₀ : Aut U) (b₀ : Aut V)
    (h : a₀.hom ≫ e₀.hom=e₀.hom ≫ b₀.hom) :
    (Aut.autMulEquivOfIso e₀) a₀=b₀ := by
  apply Aut.ext
  change e₀.inv ≫ a₀.hom ≫ e₀.hom=b₀.hom
  rw [h,←Category.assoc,e₀.inv_hom_id,Category.id_comp]

include hpower hProduct i₀ hOrbit in
private theorem geometry_source_eq : (X).obj=isoSource red := rfl
include hpower hProduct i₀ hOrbit in
private theorem geometry_target_eq : (X0).obj=isoTarget red := rfl
include hpower hProduct i₀ hOrbit in
private theorem geometry_reduction_heq : HEq (ge).hom (red).hom := by rfl
include hpower i₀ hOrbit in
private theorem geometry_source_action_heq (g : N × M) : HEq (ga g).hom (av g).hom := by rfl
include i₀ hOrbit in
private theorem geometry_target_action_heq (g : N × M) : HEq (gb g).hom (a0 g).hom := by rfl

include hpower hProduct i₀ hOrbit in
private theorem geometry_square (g : N × M) :
    (ga g).hom ≫ (ge).hom=(ge).hom ≫ (gb g).hom :=
  transfer_square_heq
    (ga g).hom (ge).hom (gb g).hom (av g).hom (red).hom (a0 g).hom
    (geometry_source_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct)
    (geometry_target_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct)
    (geometry_source_action_heq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs g)
    (geometry_reduction_heq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct)
    (geometry_target_action_heq L I p w k b e Y C0 f c v r hQuotient i₀ hOrbit a eta ha heta s hs g)
    (VaryingSkewLangReductionR8.reduction_equivariant L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct a eta ha heta s hs g)

include hpower hProduct i₀ hOrbit in
private theorem geometry_conjugates (g : N × M) :
    (Aut.autMulEquivOfIso ge) (ga g)=gb g :=
  conjugates_of_square ge (ga g) (gb g)
    (geometry_square L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs g)

include hpower i₀ hOrbit in
private opaque sealedGeometryPair : {Z : Geometry L × Geometry L // Z=(X,X0)} :=
  ⟨(X,X0),rfl⟩

local notation "sg" => sealedGeometryPair L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit
local notation "SX" => (sg).val.1
local notation "SY" => (sg).val.2

include hpower i₀ hOrbit in
private theorem source_geometry_eq : X=SX :=
  (congrArg Prod.fst (sg).property).symm
include hpower i₀ hOrbit in
private theorem target_geometry_eq : X0=SY :=
  (congrArg Prod.snd (sg).property).symm

local notation "sxEq" => source_geometry_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit
local notation "syEq" => target_geometry_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit

include hpower i₀ hOrbit in
private def transportedSourceAction : (N × M) →* Aut (SX).obj :=
  CompactSupportGeometryTransportR9.action X SX sxEq ga
include hpower i₀ hOrbit in
private def transportedTargetAction : (N × M) →* Aut (SY).obj :=
  CompactSupportGeometryTransportR9.action X0 SY syEq gb
include hpower hProduct i₀ hOrbit in
private def transportedReduction : (SX).obj ≅ (SY).obj :=
  CompactSupportGeometryTransportR9.iso X X0 SX SY sxEq syEq ge

local notation "sa" => transportedSourceAction L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs
local notation "sb" => transportedTargetAction L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs
local notation "se" => transportedReduction L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct

include hpower i₀ hOrbit in
private theorem transported_source_eq : (SX).obj=(X).obj :=
  congrArg Geometry.obj (sxEq).symm
include hpower i₀ hOrbit in
private theorem transported_target_eq : (SY).obj=(X0).obj :=
  congrArg Geometry.obj (syEq).symm
include hpower i₀ hOrbit in
private theorem transported_source_action_heq (g : N × M) :
    HEq (sa g).hom (ga g).hom :=
  CompactSupportGeometryTransportHEqR10.action_hom_heq X SX sxEq ga g
include hpower i₀ hOrbit in
private theorem transported_target_action_heq (g : N × M) :
    HEq (sb g).hom (gb g).hom :=
  CompactSupportGeometryTransportHEqR10.action_hom_heq X0 SY syEq gb g
include hpower hProduct i₀ hOrbit in
private theorem transported_reduction_heq : HEq (se).hom (ge).hom :=
  CompactSupportGeometryTransportHEqR10.iso_hom_heq X X0 SX SY sxEq syEq ge

include hpower hProduct i₀ hOrbit in
private theorem transported_square (g : N × M) :
    (sa g).hom ≫ (se).hom=(se).hom ≫ (sb g).hom :=
  transfer_square_heq
    (sa g).hom (se).hom (sb g).hom (ga g).hom (ge).hom (gb g).hom
    (transported_source_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit)
    (transported_target_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit)
    (transported_source_action_heq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs g)
    (transported_reduction_heq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct)
    (transported_target_action_heq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs g)
    (geometry_square L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs g)

include hpower hProduct i₀ hOrbit in
private def traceInput : CompactSupportEquivariantContextR9.Input L (N × M) where
  source := SX
  target := SY
  reduction := se
  sourceAction := sa
  targetAction := sb
  square := transported_square L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs

local notation "td" => traceInput L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs

include hpower hProduct i₀ hOrbit in
private opaque sealedTraceInput : {D : CompactSupportEquivariantContextR9.Input L (N × M) // D=td} :=
  ⟨td,rfl⟩

local notation "tds" => sealedTraceInput L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs

variable (C : PublishedCompactSupport L p)
variable (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
variable (ell : CoefficientPrime p)

include hpower i₀ hOrbit in
private theorem source_trace_eq (g : N × M) :
    eulerTrace C X ell av g=eulerTrace C X ell ga g := rfl

include i₀ hOrbit in
private theorem target_trace_eq (g : N × M) :
    eulerTrace C X0 ell a0 g=eulerTrace C X0 ell gb g := rfl

include hpower hProduct hSupport hIso i₀ hOrbit in
private theorem sealed_trace : CompactSupportEquivariantContextR9.Result C ell (tds).val :=
  CompactSupportEquivariantContextR9.comparison (Fact.out : p.Prime) C hSupport hIso ell (tds).val

include hpower hProduct hSupport hIso i₀ hOrbit in
private theorem input_trace : CompactSupportEquivariantContextR9.Result C ell td :=
  Eq.mp (congrArg (CompactSupportEquivariantContextR9.Result C ell) (tds).property)
    (sealed_trace L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs C hSupport hIso ell)

include hpower hProduct i₀ hOrbit in
private theorem input_result_eq : CompactSupportEquivariantContextR9.Result C ell td=
    (∀g, eulerTrace C SX ell sa g=eulerTrace C SY ell sb g) := rfl

include hpower hProduct hSupport hIso i₀ hOrbit in
private theorem transported_eulerTrace (g : N × M) :
    eulerTrace C SX ell sa g=eulerTrace C SY ell sb g :=
  (Eq.mp (input_result_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs C ell)
    (input_trace L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs C hSupport hIso ell)) g

include hpower i₀ hOrbit in
private theorem source_transported_trace (g : N × M) :
    eulerTrace C X ell ga g=eulerTrace C SX ell sa g :=
  CompactSupportGeometryTransportR9.eulerTrace_eq C ell X SX sxEq ga g

include hpower i₀ hOrbit in
private theorem target_transported_trace (g : N × M) :
    eulerTrace C X0 ell gb g=eulerTrace C SY ell sb g :=
  CompactSupportGeometryTransportR9.eulerTrace_eq C ell X0 SY syEq gb g

include hpower hProduct hSupport hIso i₀ hOrbit in
private theorem geometry_eulerTrace (g : N × M) :
    eulerTrace C X ell ga g=eulerTrace C X0 ell gb g :=
  (source_transported_trace L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs C ell g).trans
    ((transported_eulerTrace L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs C hSupport hIso ell g).trans
      (target_transported_trace L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs C ell g).symm)

include hpower hProduct hSupport hIso in
 theorem eulerTrace_reduction (g : N × M) :
    eulerTrace C X ell av g=eulerTrace C X0 ell a0 g :=
  (source_trace_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit a eta ha heta s hs C ell g).trans
    ((geometry_eulerTrace L I p w k b e Y C0 f c v r sigma hpower hQuotient i₀ hOrbit hProduct a eta ha heta s hs C hSupport hIso ell g).trans
      (target_trace_eq L I p w k b e Y C0 f c v r hQuotient i₀ hOrbit a eta ha heta s hs C ell g).symm)

end Feit.VaryingSkewLangCompactSupportR9
