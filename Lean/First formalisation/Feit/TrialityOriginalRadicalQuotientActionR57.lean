import Lean.LibrarySuggestions.Basic
import Feit.TrialityOriginalGeometricActionR57
import Feit.TrialityOriginalPrimaryAmbientR51
import Feit.CategoricalSkewRadicalActionR8
import Feit.GroupSchemeProductNormalizerR8
import Feit.HomogeneousQuotientAutomorphismsR8

/-! The SAME retained original lower coordinates normalize the product of
its actual parabolic radical. The original Levi square transports those
coordinates through positive powers; no inverse Frobenius is used.
Inner normal points and the corrected complement then give the actual lower
scheme action. Its action on the SAME homogeneous quotient is obtained by
retained quotient descent, without a supplied radical or quotient actor.
The original radical interpretation and the registered quotient existence
remain precise source applications; no cohomology comparison is asserted. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalRadicalQuotientActionR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityOriginalGeometricPacketR57
open TrialityOriginalGeometricActionR57 GroupSchemeProductNormalizerR8
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 (productMap)
open HomogeneousQuotientTranslationsR8 (Normalizes)
open SchemeAutomorphismNormalizerR8 (normalizer)

/-- The same cyclic-subgroup closure proof on its small explicit carrier. -/
private theorem cyclic_actor_normalizes
    {Cat : Type*} [Category Cat] [HasFiniteLimits Cat]
    {A : Type*} [Group A] (u : A) {G0 U0 : Cat} (j : U0 ⟶ G0)
    (r : ℕ) (rho : Subgroup.zpowers u →* Aut (product G0 (r+1)))
    (hgenerator : rho ⟨u,Subgroup.mem_zpowers u⟩=
      CategoricalSkewRotationR8.rotation G0 (1 : Aut G0) r)
    (c : Subgroup.zpowers u) :
    rho c∈normalizer (productMap j (r+1)) := by
  let c0 : Subgroup.zpowers u := ⟨u,Subgroup.mem_zpowers u⟩
  have hg : rho c0∈normalizer (productMap j (r+1)) := by
    rw [hgenerator]
    refine ⟨CategoricalSkewRotationR8.rotation U0 (1 : Aut U0) r, ?_⟩
    exact CategoricalSkewRadicalActionR8.rotation_square j
      (⊥ : Subgroup (Subgroup.zpowers u)) c0
      (1 : (⊥ : Subgroup (Subgroup.zpowers u)) →* Aut G0) (fun _=>1)
      (fun _=>by
        change j ≫ 𝟙 G0=(𝟙 U0) ≫ j
        rw [Category.comp_id,Category.id_comp]) r
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp c.property
  have he : c0^z=c := Subtype.ext hz
  rw [←he,map_zpow]
  exact (normalizer (productMap j (r+1))).zpow_mem hg z

variable {K k : Type} [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} {i : L ⟶ G}
  {sigma F : End G} {FL tauL : End L} {hFL : FL ≫ i=i ≫ F}
  {y0 : fixedPoints k F} {m : ℕ} {hroot : sigma^m=F}
  {hDomainG : FiniteModelSteinbergR11.Domain K k G sigma}
  [Fintype (fixedPoints k F)]
  {H : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG))}
  {theta : Irr (fixedPoints k FL)}
  (d : OriginalGeometricData k G L i sigma F FL tauL hFL y0
    (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)
    H theta m)

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {U : Grp (Over (Spec (CommRingCat.of k)))} (iU : U ⟶ G)
  (hsquare : tauL ≫ i=i ≫ (innerEnd k G y0.val*sigma))
  (hLeviNormalizes : ∀ l : base k ⟶ L.X,
    ∃ c : Aut U, Normalizes k (i:=iU) (pointMap k i l) c.hom)

local notation "a0" => fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
local notation "N" => normal a0
local notation "E" => (⊤ : Subgroup (Ambient a0 ⧸ N))
local notation "S0" => actualNormal N E
local notation "T0" => actualTorus N H E
local notation "C0" => complement N E d.data.upper
local notation "alpha" => TrialityCoprimeOriginalComplementR45.action N E d.data.upper
local notation "bm" => TrialityCoprimeOriginalLowerR47.lowerAction N H E d.data.upper d.data.upper_mem
local notation "hbm" => TrialityCoprimeOriginalLowerR47.lowerAction_val N H E d.data.upper d.data.upper_mem
local notation "RH" => EvenDOriginalAmbientFibreR44.lower alpha T0 bm hbm
local notation "PG" => product G (m-1+1)
local notation "PU" => product U (m-1+1)
local notation "iprod" => productMap iU (m-1+1)
local notation "psiG" => correctedEnd (hroot:=hroot) d
local notation "psiL" => innerEnd k L d.b.val*tauL
local notation "e0" => point (hroot:=hroot) d
local notation "act" => actor (hroot:=hroot) d

include hsquare in
private theorem corrected_levi_square : psiL ≫ i=i ≫ psiG := by
  have h := corrected_intertwines k i tauL (innerEnd k G y0.val*sigma) hsquare d.b.val
  simpa only [correctedEnd, map_mul, mul_assoc] using h

include hsquare in
private theorem coordinate_in_levi (n : T0) (j : Fin (m-1+1)) :
    ∃ l : base k ⟶ L.X,
      pointMap k i l=pointProjection k (Fin (m-1+1)) (fun _=>G) j (e0 n.val) := by
  let nL : (normal a0).subgroupOf H := ⟨⟨n.val.val.val,n.property⟩,n.val.property⟩
  let l : fixedPoints k FL := d.data.lower nL
  have hn : n.val.val.val.left.val=pointMap k i l.val :=
    (congrArg Subtype.val (d.data.lower_val nL)).symm
  refine ⟨l.val ≫ (psiL^j.val : End L).hom.hom, ?_⟩
  symm
  change pointProjection k (Fin (m-1+1)) (fun _=>G) j
    (HomogeneousSkewLangTranslationR8.pointTuple k (m-1) G psiG n.val.val.val.left.val)=_
  rw [HomogeneousSkewLangTranslationR8.pointTuple_coordinate]
  change n.val.val.val.left.val ≫ (psiG^j.val : End G).hom.hom=
    (l.val ≫ (psiL^j.val : End L).hom.hom) ≫ i.hom.hom
  rw [hn]
  change (l.val ≫ i.hom.hom) ≫ (psiG^j.val : End G).hom.hom=_
  have hp := congrArg (fun f : L ⟶ G => f.hom.hom)
    (SkewEndomorphismNaturalityR8.power_square i psiL psiG
      (corrected_levi_square (hroot:=hroot) d hsquare).symm j.val)
  change i.hom.hom ≫ (psiG^j.val : End G).hom.hom=
    (psiL^j.val : End L).hom.hom ≫ i.hom.hom at hp
  rw [Category.assoc,hp,←Category.assoc]

include hsquare hLeviNormalizes in
private theorem lower_point_normalizes (n : T0) :
    innerHom k PG (e0 n.val)∈normalizer iprod := by
  classical
  choose l hl using coordinate_in_levi (hroot:=hroot) d hsquare n
  choose c hc using fun j => hLeviNormalizes (l j)
  refine ⟨FiniteProductAutomorphismActionR8.automorphism (fun _ : Fin (m-1+1)=>U) c, ?_⟩
  apply (normalizes_iff_square k iprod (e0 n.val) _).mp
  change Normalizes k (i:=HomogeneousQuotientFiniteProductR8.inclusion k
    (Fin (m-1+1)) (fun _=>G) (fun _=>U) (fun _=>iU)) (e0 n.val)
    (FiniteProductAutomorphismActionR8.automorphism (fun _ : Fin (m-1+1)=>U) c).hom
  apply GroupSchemeProductNormalizerR8.normalizes
  intro j
  rw [←hl j]
  exact hc j

private theorem complement_normalizes (c : C0) : act c∈normalizer iprod :=
  cyclic_actor_normalizes d.data.upper iU (m-1) act
    (TrialityOriginalGeometricActionR57.actor_generator (hroot:=hroot) d) c

/-- The actual lower subgroup acts on the SAME original product group. -/
def lowerAmbient : RH →* Aut PG :=
  (TrialityOriginalPrimaryAmbientR51.ambientAction k PG alpha e0 act
    (point_covariance (hroot:=hroot) d)).comp (Subgroup.subtype RH)

include hsquare hLeviNormalizes in
/-- Original Levi normalization and the corrected cyclic action give the
literal scheme square on the actual product radical. -/
theorem lowerAmbient_normalizes (z : RH) :
    lowerAmbient (hroot:=hroot) d z∈normalizer iprod := by
  change innerHom k PG (e0 z.val.left)*act z.val.right∈normalizer iprod
  exact (normalizer iprod).mul_mem
    (lower_point_normalizes (hroot:=hroot) d iU hsquare hLeviNormalizes
      ⟨z.val.left,z.property⟩)
    (complement_normalizes (hroot:=hroot) d iU z.val.right)

/-- Descent supplies the actual action on this SAME homogeneous quotient. -/
def quotientAction
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k PG PU iprod) :
    RH →* Aut Q.quotient :=
  HomogeneousQuotientAutomorphismsR8.action k Q (lowerAmbient (hroot:=hroot) d)
    (fun z=>Classical.choose
      (lowerAmbient_normalizes (hroot:=hroot) d iU hsquare hLeviNormalizes z))
    (fun z=>Classical.choose_spec
      (lowerAmbient_normalizes (hroot:=hroot) d iU hsquare hLeviNormalizes z))

/-- The descended action is attached to the original quotient map. -/
theorem quotientAction_square
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k PG PU iprod) (z : RH) :
    Q.quotientMap ≫ (quotientAction (hroot:=hroot) d iU hsquare hLeviNormalizes Q z).hom=
      (lowerAmbient (hroot:=hroot) d z).hom.hom.hom ≫ Q.quotientMap :=
  HomogeneousQuotientAutomorphismsR8.action_square k Q (lowerAmbient (hroot:=hroot) d)
    (fun z=>Classical.choose
      (lowerAmbient_normalizes (hroot:=hroot) d iU hsquare hLeviNormalizes z))
    (fun z=>Classical.choose_spec
      (lowerAmbient_normalizes (hroot:=hroot) d iU hsquare hLeviNormalizes z)) z

end Feit.TrialityOriginalRadicalQuotientActionR57

-- Persistently exclude these name components from automated premise indexing only.
-- Both theorems remain public and available for explicit named applications.
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "lowerAmbient_normalizes"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "quotientAction_square"
