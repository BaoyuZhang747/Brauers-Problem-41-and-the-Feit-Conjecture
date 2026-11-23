import Feit.EvenSymplecticSelectedReturnR69
import Feit.GroupSchemeInnerEndR12
import Feit.GroupSchemePointEndPowerR11
import Feit.SkewLeviFiberEquiv
import Mathlib.Logic.Function.Iterate

/-! The SAME original point model constructs the literal inner action on MC.
The base point square derives its selected-power square, generator covariance,
normal covariance and return. No selected covariance or arbitrary Kaction is
assumed. The radical restriction and original quotient geometries remain
separate applications. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Feit.EvenSymplecticActualInnerCovarianceR69
open CyclicAutomorphismAmbient AlgebraicSchemeActionR8
open GroupSchemeFixedPointActionR8 GroupSchemePointEndPowerR11
open GroupSchemeImageNormalizerR8

variable {S : Type} [Group S]

def normalInclusion (phi : MulAut S) (L : Subgroup S) :
    (normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1) →* normal phi where
  toFun m := ⟨m.val.val, m.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem normalInclusion_conjugation (phi : MulAut S) (L : Subgroup S)
    (m : (normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1)) :
    normalInclusion phi L
      (conjugationAction ((normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1))
        (CyclicLiftQuotientR14.generator phi L 1) m) =
      SkewLeviFiberProduct.action (normal phi) (CyclicLiftQuotientR14.carrier phi L 1)
        (CyclicLiftQuotientR14.generator phi L 1) (normalInclusion phi L m) := by
  apply Subtype.ext
  rfl

theorem normal_inner_conjugation (phi : MulAut S) (L : Subgroup S)
    (m : (normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1))
    (n : normal phi) :
    SkewLeviFiberProduct.action (normal phi) (CyclicLiftQuotientR14.carrier phi L 1)
      m.val n = normalInclusion phi L m * n * (normalInclusion phi L m)⁻¹ := by
  apply Subtype.ext
  rfl

theorem generator_action (phi : MulAut S) (L : Subgroup S) (n : normal phi) :
    (normalEquiv phi).symm
      (SkewLeviFiberProduct.action (normal phi) (CyclicLiftQuotientR14.carrier phi L 1)
        (CyclicLiftQuotientR14.generator phi L 1) n) =
      phi ((normalEquiv phi).symm n) := by
  obtain ⟨s, rfl⟩ := (normalEquiv phi).surjective n
  change (normalEquiv phi).symm
    (conjugationAction (normal phi) (SemidirectProduct.inr (generatorAut phi))
      (normalEquiv phi s)) = phi ((normalEquiv phi).symm (normalEquiv phi s))
  simp only [conjugation_generator, MulEquiv.symm_apply_apply]

variable (k : Type) [Field k]
variable (GA : Grp (Over (Spec (CommRingCat.of k))))

def normalPoints (phi : MulAut S) (eta : S →* (base k ⟶ GA.X)) :
    normal phi →* (base k ⟶ GA.X) :=
  eta.comp (normalEquiv phi).symm.toMonoidHom

def actualInnerAction (phi : MulAut S) (L : Subgroup S)
    (eta : S →* (base k ⟶ GA.X)) :
    (normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1) →* Aut GA :=
  (innerHom k GA).comp ((normalPoints k GA phi eta).comp (normalInclusion phi L))

theorem point_power_square (phi : MulAut S) (Phi : End GA)
    (eta : S →* (base k ⟶ GA.X))
    (hbase : ∀ s, eta (phi s) = pointEnd k Phi (eta s))
    (d : ℕ) (s : S) : eta ((phi ^ d) s) = pointEnd k (Phi ^ d) (eta s) := by
  have hp : (phi ^ d) s = (fun x : S => phi x)^[d] s := by
    exact congrArg (fun a : Equiv.Perm S => a s) (map_pow (MulAut.toPerm S) phi d)
  have hsem : Function.Semiconj (fun x : S => eta x) (fun x : S => phi x)
      (fun x : base k ⟶ GA.X => pointEnd k Phi x) := hbase
  calc
    eta ((phi ^ d) s) = eta ((fun x : S => phi x)^[d] s) := congrArg eta hp
    _ = (fun x : base k ⟶ GA.X => pointEnd k Phi x)^[d] (eta s) :=
      hsem.iterate_right d s
    _ = pointEnd k (Phi ^ d) (eta s) := iterate_apply k Phi d (eta s)

theorem generator_covariance (phi : MulAut S) (Phi : End GA)
    (eta : S →* (base k ⟶ GA.X))
    (hbase : ∀ s, eta (phi s) = pointEnd k Phi (eta s))
    (d : ℕ) (L : Subgroup S) (n : normal (phi ^ d)) :
    normalPoints k GA (phi ^ d) eta n ≫ (Phi ^ d).hom.hom =
      normalPoints k GA (phi ^ d) eta
        (SkewLeviFiberProduct.action (normal (phi ^ d))
          (CyclicLiftQuotientR14.carrier (phi ^ d) L 1)
          (CyclicLiftQuotientR14.generator (phi ^ d) L 1) n) := by
  change pointEnd k (Phi ^ d) (eta ((normalEquiv (phi ^ d)).symm n)) =
    eta ((normalEquiv (phi ^ d)).symm
      (SkewLeviFiberProduct.action (normal (phi ^ d))
        (CyclicLiftQuotientR14.carrier (phi ^ d) L 1)
        (CyclicLiftQuotientR14.generator (phi ^ d) L 1) n))
  rw [generator_action]
  exact (point_power_square k GA phi Phi eta hbase d _).symm

theorem normal_covariance (phi : MulAut S) (L : Subgroup S)
    (eta : S →* (base k ⟶ GA.X))
    (m : (normal phi).subgroupOf (CyclicLiftQuotientR14.carrier phi L 1))
    (n : normal phi) :
    normalPoints k GA phi eta n ≫ (actualInnerAction k GA phi L eta m).hom.hom.hom =
      normalPoints k GA phi eta
        (SkewLeviFiberProduct.action (normal phi) (CyclicLiftQuotientR14.carrier phi L 1)
          m.val n) := by
  have h := inner_point k GA
    (normalPoints k GA phi eta (normalInclusion phi L m)) (base k)
    (normalPoints k GA phi eta n)
  have hbase : baseMap k (base k) = 𝟙 (base k) := by
    apply Over.OverMorphism.ext
    rfl
  simp only [hbase, Category.id_comp] at h
  change normalPoints k GA phi eta n ≫
    (innerIso k GA (normalPoints k GA phi eta (normalInclusion phi L m))).hom.hom.hom =
    normalPoints k GA phi eta
      (SkewLeviFiberProduct.action (normal phi) (CyclicLiftQuotientR14.carrier phi L 1)
        m.val n)
  rw [normal_inner_conjugation]
  simpa only [map_mul, map_inv] using h

theorem inner_covariance (phi : MulAut S) (Phi : End GA)
    (eta : S →* (base k ⟶ GA.X))
    (hbase : ∀ s, eta (phi s) = pointEnd k Phi (eta s))
    (d : ℕ) (L : Subgroup S)
    (m : (normal (phi ^ d)).subgroupOf (CyclicLiftQuotientR14.carrier (phi ^ d) L 1)) :
    (actualInnerAction k GA (phi ^ d) L eta m).hom ≫ (Phi ^ d) =
      (Phi ^ d) ≫ (actualInnerAction k GA (phi ^ d) L eta
        (conjugationAction ((normal (phi ^ d)).subgroupOf
          (CyclicLiftQuotientR14.carrier (phi ^ d) L 1))
          (CyclicLiftQuotientR14.generator (phi ^ d) L 1) m)).hom := by
  have h := inner_natural k (Phi ^ d)
    (normalPoints k GA (phi ^ d) eta (normalInclusion (phi ^ d) L m))
  have he := generator_covariance k GA phi Phi eta hbase d L
    (normalInclusion (phi ^ d) L m)
  rw [← normalInclusion_conjugation] at he
  rw [he] at h
  exact h

/-- The original point-model squares construct the selected action and all
four constant-coordinate covariance/return obligations at the SAME Phi. -/
theorem selected_original_covariance [Finite S]
    {G : Type} [Group G] (phi : MulAut S) (chi : Irr S) (L : Subgroup S)
    (f : ℕ) (hFieldOrder : orderOf phi = f)
    (e : S →* G) (frob : MulAut G) (Phi : End GA)
    (pointEquiv : G ≃* (base k ⟶ GA.X))
    (hphi : ∀ s, e (phi s) = frob (e s))
    (hPointFrob : ∀ g, pointEquiv (frob g) = pointEnd k Phi (pointEquiv g)) :
    let eta := pointEquiv.toMonoidHom.comp e
    let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
    let d := orderOf phi / c
    let rGeom := c - 1
    let psi := phi ^ d
    let B := CyclicLiftQuotientR14.carrier psi L 1
    let M := (normal psi).subgroupOf B
    let b := CyclicLiftQuotientR14.generator psi L 1
    let etaN := normalPoints k GA psi eta
    let Kactual := actualInnerAction k GA psi L eta
    orderOf (QuotientGroup.mk' M b) = rGeom + 1 ∧
      Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
      (∀ m, (Kactual m).hom ≫ (Phi ^ d) =
        (Phi ^ d) ≫ (Kactual (conjugationAction M b m)).hom) ∧
      (∀ (m : M) (n : normal psi), etaN n ≫ (Kactual m).hom.hom.hom =
        etaN (SkewLeviFiberProduct.action (normal psi) B m.val n)) ∧
      (∀ n : normal psi, etaN n ≫ (Phi ^ d).hom.hom =
        etaN (SkewLeviFiberProduct.action (normal psi) B b n)) ∧
      (Phi ^ d) ^ (rGeom + 1) = (Phi ^ f) ≫
        (Kactual (CyclicQuotientActionExtension.powerElement M b)).hom := by
  intro eta c d rGeom psi B M b etaN Kactual
  have hbase : ∀ s, eta (phi s) = pointEnd k Phi (eta s) := by
    intro s
    change pointEquiv (e (phi s)) = pointEnd k Phi (pointEquiv (e s))
    exact (congrArg pointEquiv (hphi s)).trans (hPointFrob (e s))
  obtain ⟨_, _, _, hgen, horder, hreturn, _, hpower⟩ :=
    EvenSymplecticSelectedReturnR69.selected_return_data phi chi L f hFieldOrder Phi
  refine ⟨horder, hgen, inner_covariance k GA phi Phi eta hbase d L,
    normal_covariance k GA psi L eta, generator_covariance k GA phi Phi eta hbase d L, ?_⟩
  have hpowerExact : CyclicQuotientActionExtension.powerElement M b = 1 := hpower
  rw [hpowerExact, map_one]
  change (Phi ^ d) ^ (rGeom + 1) = (Phi ^ f) ≫ 𝟙 GA
  exact hreturn.trans (Category.comp_id _).symm

end Feit.EvenSymplecticActualInnerCovarianceR69
