import Feit.GeneralReductiveDLSourceR57
import Feit.HigherBSymplecticUnipotentSourceR57
import Feit.IntegerWeightSchemeCocharacterR6
import Feit.AlgebraicSchemeBasePointsR8
import Feit.ImportedCategoryTheoryMonoidalCartesianGrpR6
import Feit.ImportedLinearAlgebraRootSystemDefsR8

/-! WORK: literal original torus/root dictionary for the fixed BDR application.
No source clause, inhabitant, registration or theorem is asserted here.
The Hom types below are group-scheme morphisms, with their canonical abelian
group operations. The all-affine coordinates fix the actual Laurent variable.
The positive norm uses one fixed prime-to-p roots-of-unity identification.
The actual original root/parabolic identification is still an application
obligation; constructing abstract values of these records is not that result.
No root classification, generic Lie theory or cohomology is reconstructed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Feit.OriginalBDRActualTorusDataR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

abbrev Gm (K : Type) [Field K] :=
  IntegerWeightSchemeCocharacterR6.multiplicativeGroup K

abbrev Characters (K : Type) [Field K]
    (T : Grp (Over (Spec (CommRingCat.of K)))) := Additive (T ⟶ Gm K)

abbrev Cocharacters (K : Type) [Field K]
    (T : Grp (Over (Spec (CommRingCat.of K)))) := Additive (Gm K ⟶ T)

/-- The actual coordinate map, not an arbitrary identification of points. -/
def gmCoordinate {K : Type} [Field K] (A : CommAlgCat K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (Gm K).X) : A :=
  (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage x).unop.hom)
    (LaurentPolynomial.T (1 : ℤ))

/-- Literal units of every coefficient algebra, normalized by Laurent T. -/
structure UnitCoordinates (K : Type) [Field K] where
  points : ∀ A : CommAlgCat K,
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (Gm K).X) ≃* Aˣ
  coordinate : ∀ (A : CommAlgCat K) x,
    (points A x : A) = gmCoordinate A x
  natural : ∀ (A B : CommAlgCat K) (f : A ⟶ B) x,
    points B ((algSpec (CommRingCat.of K)).map f.op ≫ x) =
      Units.map f.hom.toRingHom.toMonoidHom (points A x)

def unitPoint {K : Type} [Field K] (c : UnitCoordinates K) (z : Kˣ) :
    base K ⟶ (Gm K).X :=
  AlgebraicSchemeBasePointsR8.pointEquiv K (Gm K)
    ((c.points (CommAlgCat.of K K)).symm z)

def unitValue {K : Type} [Field K] (c : UnitCoordinates K)
    (x : base K ⟶ (Gm K).X) : Kˣ :=
  c.points (CommAlgCat.of K K)
    ((AlgebraicSchemeBasePointsR8.pointEquiv K (Gm K)).symm x)

/-- A closed additive root subgroup, with its full natural point functor. -/
structure RootGroup {K : Type} [Field K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) where
  U : Grp (Over (Spec (CommRingCat.of K)))
  i : U ⟶ G
  closed : IsClosedImmersion i.hom.hom.left
  coordinates : ∀ A : CommAlgCat K,
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ U.X) ≃* Multiplicative A
  natural : ∀ (A B : CommAlgCat K) (f : A ⟶ B) x,
    coordinates B ((algSpec (CommRingCat.of K)).map f.op ≫ x) =
      Multiplicative.ofAdd (f.hom (Multiplicative.toAdd (coordinates A x)))

def rootPoint {K : Type} [Field K]
    {G : Grp (Over (Spec (CommRingCat.of K)))}
    (u : RootGroup G) (A : CommAlgCat K) (a : A) :
    (algSpec (CommRingCat.of K)).obj (op A) ⟶ G.X :=
  (u.coordinates A).symm (Multiplicative.ofAdd a) ≫ u.i.hom.hom

def HasRootWeight {K : Type} [Field K] [IsCommMonObj (Gm K).X]
    (c : UnitCoordinates K)
    {G T : Grp (Over (Spec (CommRingCat.of K)))}
    (iT : T ⟶ G) (chi : T ⟶ Gm K) : Prop :=
  chi ≠ 1 ∧ ∃ u : RootGroup G,
    ∀ (A : CommAlgCat K)
      (t : (algSpec (CommRingCat.of K)).obj (op A) ⟶ T.X) (a : A),
      (t ≫ iT.hom.hom) * rootPoint u A a * (t ≫ iT.hom.hom)⁻¹ =
        rootPoint u A ((c.points A (t ≫ chi.hom.hom) : A) * a)

/-- Fixed original complete roots and their actual rank-one coroot matching.
The completeness and matching are explicit structural identifications, not
deduced from an arbitrary indexed family. The rank-one product fixes signs. -/
structure RootDatumOn {K : Type} [Field K]
    [IsCommMonObj (Gm K).X] (c : UnitCoordinates K)
    {G T : Grp (Over (Spec (CommRingCat.of K)))}
    [IsCommMonObj T.X] (iT : T ⟶ G) (I : Type) [Finite I] where
  datum : RootPairing I ℤ (Characters K T) (Cocharacters K T)
  finiteCharacters : Module.Finite ℤ (Characters K T)
  finiteCocharacters : Module.Finite ℤ (Cocharacters K T)
  evaluation : ∀ x : Characters K T, ∀ y : Cocharacters K T,
    Additive.toMul y ≫ Additive.toMul x =
      (𝟙 (Gm K) : Gm K ⟶ Gm K) ^ (datum.toLinearMap x y)
  groups : I → RootGroup G
  complete : ∀ chi : T ⟶ Gm K,
    HasRootWeight c iT chi ↔ ∃ a : I, Additive.toMul (datum.root a) = chi
  root_action : ∀ (a : I) (A : CommAlgCat K)
      (t : (algSpec (CommRingCat.of K)).obj (op A) ⟶ T.X) (z : A),
    (t ≫ iT.hom.hom) * rootPoint (groups a) A z * (t ≫ iT.hom.hom)⁻¹ =
      rootPoint (groups a) A
        ((c.points A (t ≫ (Additive.toMul (datum.root a)).hom.hom) : A) * z)
  negative : I → I
  root_negative : ∀ a, datum.root (negative a) = -datum.root a
  coroot_rank_one : ∀ (a : I) (A : CommAlgCat K) (z : Aˣ),
    (c.points A).symm z ≫
        (Additive.toMul (datum.coroot a) ≫ iT).hom.hom =
      rootPoint (groups a) A (z : A) *
      rootPoint (groups (negative a)) A (-((z⁻¹ : Aˣ) : A)) *
      rootPoint (groups a) A (z : A) *
      (rootPoint (groups a) A (-1) * rootPoint (groups (negative a)) A 1 *
        rootPoint (groups a) A (-1))

/-- The fixed actual dual root data, on the full character/cocharacter lattices.
Positive Frobenius is a separate transpose square; it is not RootPairing.Aut. -/
structure DualRootData {K : Type} [Field K] [IsCommMonObj (Gm K).X]
    (c : UnitCoordinates K)
    {G Gstar T Tstar : Grp (Over (Spec (CommRingCat.of K)))}
    [IsCommMonObj T.X] [IsCommMonObj Tstar.X]
    (iT : T ⟶ G) (iTstar : Tstar ⟶ Gstar)
    (I J : Type) [Finite I] [Finite J] where
  primal : RootDatumOn c iT I
  dual : RootDatumOn c iTstar J
  delta : Characters K T ≃+ Cocharacters K Tstar
  deltaDual : Characters K Tstar ≃+ Cocharacters K T
  transpose : ∀ x y,
    primal.datum.toLinearMap x (deltaDual y) = dual.datum.toLinearMap y (delta x)
  roots : I ≃ J
  root_coroot : ∀ a, delta (primal.datum.root a) = dual.datum.coroot (roots a)
  coroot_root : ∀ a, deltaDual (dual.datum.root (roots a)) = primal.datum.coroot a

/-- ONE fixed prime-to-p root-of-unity identification. Its range condition
excludes the other units of cyclotomicClosure; no field map K to C is used. -/
structure RootsOfUnityIdentification (K : Type) [Field K] (p : ℕ) where
  j : Kˣ →* cyclotomicClosureˣ
  injective : Function.Injective j
  range_exact : ∀ z : cyclotomicClosureˣ,
    (∃ a : Kˣ, j a = z) ↔ ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ z^n = 1
  zeta : ℕ → Kˣ
  zeta_order : ∀ k : ℕ, 0 < k → orderOf (zeta k) = p^k - 1
  normalization : ∀ k : ℕ, 0 < k →
    ((j (zeta k) : cyclotomicClosure) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((p^k - 1 : ℕ) : ℂ))

abbrev TorusIndex := HigherBSymplecticUnipotentSourceR57.TorusIndex

/-- The full torus index is reused generically; no symplectic-family theorem. -/
structure TorusRealization (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    {M : Grp (Over (Spec (CommRingCat.of K)))} (sigmaM : End M)
    (t : TorusIndex K M sigmaM) where
  data : GeneralReductiveDLSourceR57.Model F K
  upper : data.G ≅ M
  lower : data.M ≅ t.T
  upperFrobenius : data.sigma ≫ upper.hom = upper.hom ≫ sigmaM
  lowerFrobenius : data.sigmaM ≫ lower.hom = lower.hom ≫ t.sigmaT
  inclusion : data.iM ≫ data.iP ≫ upper.hom = lower.hom ≫ t.i
  upperFixed : fixedPoints K data.sigma ≃* fixedPoints K sigmaM
  upperFixed_val : ∀ x, (upperFixed x).val = x.val ≫ upper.hom.hom.hom

/-- One torus-pair representative attached by actual inner conjugations to
the same original base tori. The dual character map is transported below. -/
structure TorusPair {K : Type} [Field K]
    {M Mstar T0 T0star : Grp (Over (Spec (CommRingCat.of K)))}
    (i0 : T0 ⟶ M) (i0star : T0star ⟶ Mstar)
    (sigmaM : End M) (sigmaMstar : End Mstar)
    (t : TorusIndex K M sigmaM) where
  dualTorus : TorusIndex K Mstar sigmaMstar
  primalIso : t.T ≅ T0
  dualIso : dualTorus.T ≅ T0star
  g : base K ⟶ M.X
  gstar : base K ⟶ Mstar.X
  primal_inner : ∀ (A : Over (Spec (CommRingCat.of K))) (x : A ⟶ t.T.X),
    x ≫ (primalIso.hom ≫ i0).hom.hom =
      (baseMap K A ≫ g)⁻¹ * (x ≫ t.i.hom.hom) * (baseMap K A ≫ g)
  dual_inner : ∀ (A : Over (Spec (CommRingCat.of K))) (x : A ⟶ dualTorus.T.X),
    x ≫ (dualIso.hom ≫ i0star).hom.hom =
      (baseMap K A ≫ gstar)⁻¹ * (x ≫ dualTorus.i.hom.hom) * (baseMap K A ≫ gstar)

def transportedDual {K : Type} [Field K] [IsCommMonObj (Gm K).X]
    {M Mstar T0 T0star : Grp (Over (Spec (CommRingCat.of K)))}
    [IsCommMonObj T0star.X]
    {i0 : T0 ⟶ M} {i0star : T0star ⟶ Mstar}
    {sigmaM : End M} {sigmaMstar : End Mstar} {t : TorusIndex K M sigmaM}
    (delta : Characters K T0 ≃+ Cocharacters K T0star)
    (D : TorusPair i0 i0star sigmaM sigmaMstar t) (chi : t.T ⟶ Gm K) :
    Gm K ⟶ D.dualTorus.T :=
  Additive.toMul (delta (Additive.ofMul (D.primalIso.inv ≫ chi))) ≫ D.dualIso.inv

/-- Taylor 2018 6.5's ACTUAL positive splitting power and transpose equation.
These are equations on all characters, not a guessed scalar on abstract roots. -/
structure NormCoordinates {K : Type} [Field K] [IsCommMonObj (Gm K).X]
    {M Mstar T0 T0star : Grp (Over (Spec (CommRingCat.of K)))}
    [IsCommMonObj T0star.X]
    {i0 : T0 ⟶ M} {i0star : T0star ⟶ Mstar}
    {sigmaM : End M} {sigmaMstar : End Mstar} {t : TorusIndex K M sigmaM}
    (delta : Characters K T0 ≃+ Cocharacters K T0star)
    (D : TorusPair i0 i0star sigmaM sigmaMstar t) (p : ℕ) where
  n : ℕ
  k : ℕ
  positive_n : 0 < n
  positive_k : 0 < k
  transpose : ∀ chi : t.T ⟶ Gm K,
    transportedDual delta D (t.sigmaT ≫ chi) =
      transportedDual delta D chi ≫ D.dualTorus.sigmaT
  split : ∀ chi : D.dualTorus.T ⟶ Gm K,
    (D.dualTorus.sigmaT ^ n : End D.dualTorus.T) ≫ chi = chi^(p^k)

/-- Literal positive norm, embedded in the SAME actual dual Levi. -/
def dualParameter {K : Type} [Field K] [IsCommMonObj (Gm K).X]
    {M Mstar T0 T0star : Grp (Over (Spec (CommRingCat.of K)))}
    [IsCommMonObj T0star.X]
    {i0 : T0 ⟶ M} {i0star : T0star ⟶ Mstar}
    {sigmaM : End M} {sigmaMstar : End Mstar} {t : TorusIndex K M sigmaM}
    (c : UnitCoordinates K) (p : ℕ) (j : RootsOfUnityIdentification K p)
    (delta : Characters K T0 ≃+ Cocharacters K T0star)
    (D : TorusPair i0 i0star sigmaM sigmaMstar t)
    (N : NormCoordinates delta D p) (chi : t.T ⟶ Gm K) : base K ⟶ Mstar.X :=
  pointMap K D.dualTorus.i
    (LangNormCarrier.twistedProduct (pointEnd K D.dualTorus.sigmaT)
      (unitPoint c (j.zeta N.k) ≫ (transportedDual delta D chi).hom.hom) N.n)


/-- One literal general-parabolic torus model for EVERY actual stable maximal
torus, with the same original dual datum and normalized positive norm. -/
structure TorusFamily (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    [IsCommMonObj (Gm K).X]
    {M Mstar T0 T0star : Grp (Over (Spec (CommRingCat.of K)))}
    [IsCommMonObj T0star.X]
    (i0 : T0 ⟶ M) (i0star : T0star ⟶ Mstar)
    (sigmaM : End M) (sigmaMstar : End Mstar)
    (delta : Characters K T0 ≃+ Cocharacters K T0star) (p : ℕ) where
  realization : ∀ t : TorusIndex K M sigmaM, TorusRealization F K sigmaM t
  pair : ∀ t : TorusIndex K M sigmaM, TorusPair i0 i0star sigmaM sigmaMstar t
  norm : ∀ t : TorusIndex K M sigmaM, NormCoordinates delta (pair t) p

/-- The prescribed R_T evaluated at the literal character j after chi.
No independent ordinary function or membership predicate is supplied. -/
def torusInduction {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (c : UnitCoordinates K) (p : ℕ) (j : RootsOfUnityIdentification K p)
    {M : Grp (Over (Spec (CommRingCat.of K)))} {sigmaM : End M}
    (t : TorusIndex K M sigmaM) (D : TorusRealization F K sigmaM t)
    (chi : t.T ⟶ Gm K) : fixedPoints K sigmaM → ℂ :=
  fun x => (P.induction D.data
    (fun z => (j.j (unitValue c (z.val ≫ (D.lower.hom ≫ chi).hom.hom)) : cyclotomicClosure))
    (D.upperFixed.symm x) : ℂ)

/-- Taylor 6.9's rational-series carrier: ALL actual torus characters,
nonzero prescribed DL occurrence and rational conjugacy of the positive norm.
The original actual root/dual and torus-family interpretation is still explicit;
this definition does not certify an arbitrary dictionary as that interpretation. -/
def rationalSeries {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    [IsCommMonObj (Gm K).X]
    {M Mstar T0 T0star : Grp (Over (Spec (CommRingCat.of K)))}
    [IsCommMonObj T0star.X]
    {i0 : T0 ⟶ M} {i0star : T0star ⟶ Mstar}
    {sigmaM : End M} {sigmaMstar : End Mstar}
    [Finite (fixedPoints K sigmaM)]
    (P : GeneralReductiveDLSourceR57.PublishedSource (F := F) (K := K))
    (c : UnitCoordinates K) (p : ℕ) (j : RootsOfUnityIdentification K p)
    (delta : Characters K T0 ≃+ Cocharacters K T0star)
    (D : TorusFamily F K i0 i0star sigmaM sigmaMstar delta p)
    (s : fixedPoints K sigmaMstar) : Set (Irr (fixedPoints K sigmaM)) :=
  fun beta => ∃ t : TorusIndex K M sigmaM, ∃ chi : t.T ⟶ Gm K,
    characterInnerProduct (torusInduction P c p j t (D.realization t) chi)
      (beta : fixedPoints K sigmaM → ℂ) ≠ 0 ∧
    ∃ g : fixedPoints K sigmaMstar,
      dualParameter c p j delta (D.pair t) (D.norm t) chi = g.val * s.val * g.val⁻¹

end Feit.OriginalBDRActualTorusDataR57
