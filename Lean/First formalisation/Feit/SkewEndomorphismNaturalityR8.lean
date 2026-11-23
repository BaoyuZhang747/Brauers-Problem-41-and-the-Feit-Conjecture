import Feit.SkewGroupSchemeFixedR8

/-! Naturality of the literal skew fixed-object comparison, including its
restriction along an actual equivariant inclusion. The final power formula
uses actual sigma/psi commutation and computes all product projections.
All statements are morphism identities, hence apply to genuine group schemes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SkewEndomorphismNaturalityR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product diagonal diagonal_projection)
open SkewGroupSchemeFixedR8

def productMap {M G : C} (i : M ⟶ G) (r : ℕ) : product M r ⟶ product G r :=
  Pi.lift (fun j : Fin r => Pi.π (fun _ : Fin r => M) j ≫ i)

@[reassoc] theorem productMap_projection {M G : C} (i : M ⟶ G) (r : ℕ) (j : Fin r) :
    productMap i r ≫ Pi.π (fun _ : Fin r => G) j = Pi.π (fun _ : Fin r => M) j ≫ i :=
  Pi.lift_π _ _

theorem power_square {M G : C} (i : M ⟶ G) (psiM : End M) (psiG : End G)
    (hpsi : i ≫ psiG = psiM ≫ i) (r : ℕ) :
    i ≫ (psiG^r : End G) = (psiM^r : End M) ≫ i := by
  induction r with
  | zero => simp only [pow_zero,End.one_def,Category.comp_id,Category.id_comp]
  | succ r ih =>
    calc
      i ≫ (psiG^(r+1) : End G) = (i ≫ (psiG^r : End G)) ≫ psiG := by
        simp only [pow_succ',End.mul_def,Category.assoc]
      _ = (psiM^r : End M) ≫ (i ≫ psiG) := by rw [ih,Category.assoc]
      _ = (psiM^(r+1) : End M) ≫ i := by
        rw [hpsi]
        simp only [pow_succ',End.mul_def,Category.assoc]

theorem inverse_square {M G : C} (i : M ⟶ G) (sigmaM : Aut M) (sigmaG : Aut G)
    (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i) :
    i ≫ sigmaG.inv = sigmaM.inv ≫ i := by
  calc
    i ≫ sigmaG.inv = (sigmaM.inv ≫ sigmaM.hom) ≫ i ≫ sigmaG.inv := by
      rw [sigmaM.inv_hom_id,Category.id_comp]
    _ = sigmaM.inv ≫ (sigmaM.hom ≫ i) ≫ sigmaG.inv := by simp only [Category.assoc]
    _ = sigmaM.inv ≫ (i ≫ sigmaG.hom) ≫ sigmaG.inv := by rw [←hsigma]
    _ = sigmaM.inv ≫ i := by
      simp only [Category.assoc,sigmaG.hom_inv_id,Category.comp_id]

theorem diagonal_natural {M G : C} (i : M ⟶ G) (psiM : End M) (psiG : End G)
    (hpsi : i ≫ psiG = psiM ≫ i) (r : ℕ) :
    diagonal M psiM r ≫ productMap i r = i ≫ diagonal G psiG r := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc,productMap_projection,
    CyclicEndomorphismFixedR8.diagonal_projection_assoc,diagonal_projection]
  exact (power_square i psiM psiG hpsi j.val).symm

theorem productMap_skew {M G : C} (i : M ⟶ G) (sigmaM : Aut M) (sigmaG : Aut G)
    (psiM : End M) (psiG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (r : ℕ) :
    productMap i r ≫ skewEnd G sigmaG psiG r =
      skewEnd M sigmaM psiM r ≫ productMap i r := by
  cases r with
  | zero => simp only [skewEnd,End.one_def,Category.comp_id,Category.id_comp]
  | succ r =>
    have hi := inverse_square i sigmaM sigmaG hsigma
    have hw : i ≫ psiG ≫ sigmaG.inv = psiM ≫ sigmaM.inv ≫ i := by
      rw [←Category.assoc,hpsi,Category.assoc,hi]
    apply Pi.hom_ext
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [Category.assoc,skew_zero,productMap_projection_assoc,
        productMap_projection,skew_zero_assoc] using
        congrArg (fun f => Pi.π (fun _ : Fin (r+1) => M) (Fin.last r) ≫ f) hw
    · simpa only [Category.assoc,skew_succ,productMap_projection_assoc,
        productMap_projection,skew_succ_assoc] using
        congrArg (fun f => Pi.π (fun _ : Fin (r+1) => M) k.castSucc ≫ f) hpsi

def fixedMap {M G : C} (i : M ⟶ G) (FM : End M) (FG : End G)
    (hF : i ≫ FG = FM ≫ i) : fixedGroup M FM ⟶ fixedGroup G FG :=
  equalizer.lift (equalizer.ι FM (𝟙 M) ≫ i) (by
    rw [Category.comp_id,Category.assoc,hF,←Category.assoc,equalizer.condition,Category.comp_id])

@[reassoc] theorem fixedMap_inclusion {M G : C} (i : M ⟶ G) (FM : End M) (FG : End G)
    (hF : i ≫ FG = FM ≫ i) :
    fixedMap i FM FG hF ≫ equalizer.ι FG (𝟙 G) = equalizer.ι FM (𝟙 M) ≫ i :=
  equalizer.lift_ι _ _

def fixedProductMap {M G : C} (i : M ⟶ G) (sigmaM : Aut M) (sigmaG : Aut G)
    (psiM : End M) (psiG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (r : ℕ) :
    fixedProduct M sigmaM psiM r ⟶ fixedProduct G sigmaG psiG r :=
  fixedMap (productMap i r) (skewEnd M sigmaM psiM r) (skewEnd G sigmaG psiG r)
    (productMap_skew i sigmaM sigmaG psiM psiG hsigma hpsi r)

@[reassoc] theorem fixedProductMap_inclusion {M G : C} (i : M ⟶ G)
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i) (hpsi : i ≫ psiG = psiM ≫ i) (r : ℕ) :
    fixedProductMap i sigmaM sigmaG psiM psiG hsigma hpsi r ≫
      equalizer.ι (skewEnd G sigmaG psiG r) (𝟙 _) =
        equalizer.ι (skewEnd M sigmaM psiM r) (𝟙 _) ≫ productMap i r :=
  fixedMap_inclusion _ _ _ _

theorem fixedIso_natural {M G : C} (i : M ⟶ G)
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hr : 0<r) (hM : (psiM^r : End M) = FM ≫ sigmaM.hom)
    (hG : (psiG^r : End G) = FG ≫ sigmaG.hom) :
    fixedProductMap i sigmaM sigmaG psiM psiG hsigma hpsi r ≫
      (fixedIso G sigmaG psiG FG r hr hG).hom =
        (fixedIso M sigmaM psiM FM r hr hM).hom ≫ fixedMap i FM FG hF := by
  apply equalizer.hom_ext
  rw [Category.assoc,fixedIso_first,←Category.assoc,fixedProductMap_inclusion]
  rw [Category.assoc,productMap_projection]
  rw [Category.assoc,fixedMap_inclusion]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ i)
    (fixedIso_first M sigmaM psiM FM r hr hM).symm

theorem fixedIso_inverse_natural {M G : C} (i : M ⟶ G)
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hr : 0<r) (hM : (psiM^r : End M) = FM ≫ sigmaM.hom)
    (hG : (psiG^r : End G) = FG ≫ sigmaG.hom) :
    fixedMap i FM FG hF ≫ (fixedIso G sigmaG psiG FG r hr hG).inv =
      (fixedIso M sigmaM psiM FM r hr hM).inv ≫
        fixedProductMap i sigmaM sigmaG psiM psiG hsigma hpsi r := by
  apply (cancel_mono (fixedIso G sigmaG psiG FG r hr hG).hom).mp
  rw [Category.assoc,(fixedIso G sigmaG psiG FG r hr hG).inv_hom_id,Category.comp_id,Category.assoc,
    fixedIso_natural i sigmaM sigmaG psiM psiG FM FG hsigma hpsi hF r hr hM hG,
    ←Category.assoc,(fixedIso M sigmaM psiM FM r hr hM).inv_hom_id,Category.id_comp]

section Powers
variable (G : C) (sigma : Aut G) (psi : End G)

theorem projection_before_wrap (r k j : ℕ) (hkj : k+j<r+1) :
    (skewEnd G sigma psi (r+1)^k : End (product G (r+1))) ≫
      Pi.π (fun _ : Fin (r+1) => G) ⟨k+j,hkj⟩ =
    Pi.π (fun _ : Fin (r+1) => G) ⟨j,by omega⟩ ≫ (psi^k : End G) := by
  induction k with
  | zero => simp only [pow_zero,End.one_def,Category.id_comp,Category.comp_id,Nat.zero_add]
  | succ k ih =>
    have hk : k+j<r := by omega
    have hj : (⟨k+1+j,hkj⟩ : Fin (r+1)) = (⟨k+j,hk⟩ : Fin r).succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [hj,pow_succ',End.mul_def,Category.assoc,skew_succ]
    change (skewEnd G sigma psi (r+1)^k : End (product G (r+1))) ≫
      Pi.π (fun _ : Fin (r+1) => G) ⟨k+j,by omega⟩ ≫ psi = _
    rw [←Category.assoc,ih (by omega)]
    simp only [pow_succ',End.mul_def,Category.assoc]

theorem projection_zero_power (r k : ℕ) (hk : k≤r) :
    (skewEnd G sigma psi (r+1)^(k+1) : End (product G (r+1))) ≫
      Pi.π (fun _ : Fin (r+1) => G) 0 =
    Pi.π (fun _ : Fin (r+1) => G) ⟨r-k,by omega⟩ ≫ (psi^(k+1) : End G) ≫ sigma.inv := by
  have hp := projection_before_wrap G sigma psi r k (r-k) (by omega)
  have hlast : (⟨k+(r-k),by omega⟩ : Fin (r+1)) = Fin.last r := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  rw [hlast] at hp
  rw [pow_succ',End.mul_def,Category.assoc,skew_zero,←Category.assoc,hp]
  simp only [Category.assoc,pow_succ',End.mul_def]

theorem power_projection (F : End G) (r : ℕ)
    (hcomm : sigma.hom ≫ psi = psi ≫ sigma.hom)
    (hpower : (psi^(r+1) : End G) = F ≫ sigma.hom) (i : Fin (r+1)) :
    (skewEnd G sigma psi (r+1)^(r+1) : End (product G (r+1))) ≫
      Pi.π (fun _ : Fin (r+1) => G) i = Pi.π (fun _ : Fin (r+1) => G) i ≫ F := by
  have hi : i.val≤r := by omega
  have hb := projection_before_wrap G sigma psi r i.val 0 (by omega)
  have hi' : (⟨i.val+0,by omega⟩ : Fin (r+1)) = i := by ext; simp
  rw [hi'] at hb
  change (skewEnd G sigma psi (r+1)^i.val : End (product G (r+1))) ≫
    Pi.π (fun _ : Fin (r+1) => G) i =
      Pi.π (fun _ : Fin (r+1) => G) 0 ≫ (psi^i.val : End G) at hb
  have hz := projection_zero_power G sigma psi r (r-i.val) (by omega)
  have hri : (⟨r-(r-i.val),by omega⟩ : Fin (r+1)) = i := by ext; simp only; omega
  rw [hri] at hz
  have hinv : sigma.inv ≫ psi = psi ≫ sigma.inv :=
    (inverse_square psi sigma sigma hcomm.symm).symm
  have hc := power_square sigma.inv psi psi hinv i.val
  have hsum : r+1=i.val+(r-i.val+1) := by omega
  have hjoin : (psi^(r-i.val+1) : End G) ≫ (psi^i.val : End G) = (psi^(r+1) : End G) := by
    calc
      _ = (psi^i.val * psi^(r-i.val+1) : End G) := rfl
      _ = (psi^(i.val+(r-i.val+1)) : End G) := (pow_add psi _ _).symm
      _ = (psi^(r+1) : End G) := congrArg (fun k : ℕ => (psi^k : End G)) hsum.symm
  calc
    (skewEnd G sigma psi (r+1)^(r+1) : End (product G (r+1))) ≫
        Pi.π (fun _ : Fin (r+1) => G) i =
      (skewEnd G sigma psi (r+1)^(r-i.val+1) : End (product G (r+1))) ≫
        (skewEnd G sigma psi (r+1)^i.val : End (product G (r+1))) ≫
          Pi.π (fun _ : Fin (r+1) => G) i := by
      have hp : (skewEnd G sigma psi (r+1)^(r+1) : End (product G (r+1))) =
          (skewEnd G sigma psi (r+1)^(i.val+(r-i.val+1)) : End (product G (r+1))) :=
        congrArg (fun k : ℕ => (skewEnd G sigma psi (r+1)^k : End (product G (r+1)))) hsum
      rw [hp,pow_add,End.mul_def,Category.assoc]
    _ = (skewEnd G sigma psi (r+1)^(r-i.val+1) : End (product G (r+1))) ≫
        Pi.π (fun _ : Fin (r+1) => G) 0 ≫ (psi^i.val : End G) := by rw [hb]
    _ = Pi.π (fun _ : Fin (r+1) => G) i ≫ (psi^(r-i.val+1) : End G) ≫
        sigma.inv ≫ (psi^i.val : End G) := by rw [←Category.assoc,hz]; simp only [Category.assoc]
    _ = Pi.π (fun _ : Fin (r+1) => G) i ≫ (psi^(r+1) : End G) ≫ sigma.inv := by
      calc
        _ = Pi.π (fun _ : Fin (r+1) => G) i ≫ (psi^(r-i.val+1) : End G) ≫
            (psi^i.val : End G) ≫ sigma.inv := by
          exact congrArg (fun f : End G => Pi.π (fun _ : Fin (r+1) => G) i ≫
            (psi^(r-i.val+1) : End G) ≫ f) hc
        _ = Pi.π (fun _ : Fin (r+1) => G) i ≫
            ((psi^(r-i.val+1) : End G) ≫ (psi^i.val : End G)) ≫ sigma.inv := by
          simp only [Category.assoc]
        _ = _ := by rw [hjoin]
    _ = Pi.π (fun _ : Fin (r+1) => G) i ≫ F := by
      rw [hpower]
      simp only [Category.assoc,sigma.hom_inv_id,Category.comp_id]

theorem skewEnd_pow (F : End G) (r : ℕ) (hr : 0<r)
    (hcomm : sigma.hom ≫ psi = psi ≫ sigma.hom)
    (hpower : (psi^r : End G) = F ≫ sigma.hom) :
    (skewEnd G sigma psi r^r : End (product G r)) = productMap F r := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r =>
    apply Pi.hom_ext
    intro i
    rw [productMap_projection]
    exact power_projection G sigma psi F r hcomm hpower i
end Powers

section Schemes
variable (K : Type u) [Field K]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance
variable {M G : Grp (Over (Spec (CommRingCat.of K)))}

theorem schemeTuple_natural (i : M ⟶ G) (psiM : End M) (psiG : End G)
    (hpsi : i ≫ psiG = psiM ≫ i) (r : ℕ) :
    (diagonal M psiM r).hom.hom.left ≫ (productMap i r).hom.hom.left =
      i.hom.hom.left ≫ (diagonal G psiG r).hom.hom.left :=
  congrArg (fun f => f.hom.hom.left) (diagonal_natural i psiM psiG hpsi r)

theorem schemeFixedIso_natural (i : M ⟶ G)
    (sigmaM : Aut M) (sigmaG : Aut G) (psiM : End M) (psiG : End G)
    (FM : End M) (FG : End G) (hsigma : i ≫ sigmaG.hom = sigmaM.hom ≫ i)
    (hpsi : i ≫ psiG = psiM ≫ i) (hF : i ≫ FG = FM ≫ i)
    (r : ℕ) (hr : 0<r) (hM : (psiM^r : End M) = FM ≫ sigmaM.hom)
    (hG : (psiG^r : End G) = FG ≫ sigmaG.hom) :
    (fixedProductMap i sigmaM sigmaG psiM psiG hsigma hpsi r).hom.hom.left ≫
      (schemeFixedIso K G sigmaG psiG FG r hr hG).hom =
        (schemeFixedIso K M sigmaM psiM FM r hr hM).hom ≫
          (fixedMap i FM FG hF).hom.hom.left :=
  congrArg (fun f => f.hom.hom.left)
    (fixedIso_natural i sigmaM sigmaG psiM psiG FM FG hsigma hpsi hF r hr hM hG)

theorem schemeSkewEnd_pow (sigma : Aut G) (psi F : End G) (r : ℕ) (hr : 0<r)
    (hcomm : sigma.hom ≫ psi = psi ≫ sigma.hom)
    (hpower : (psi^r : End G) = F ≫ sigma.hom) :
    (End.of (skewEnd G sigma psi r).hom.hom.left)^r =
      (productMap F r).hom.hom.left := by
  let forget := Grp.forget (Over (Spec (CommRingCat.of K))) ⋙ Over.forget (Spec (CommRingCat.of K))
  have hp := (Functor.mapEnd (product G r) forget).map_pow (skewEnd G sigma psi r) r
  change (skewEnd G sigma psi r^r : End (product G r)).hom.hom.left =
    (End.of (skewEnd G sigma psi r).hom.hom.left)^r at hp
  exact hp.symm.trans (congrArg (fun f => f.hom.hom.left)
    (skewEnd_pow G sigma psi F r hr hcomm hpower))
end Schemes
end Feit.SkewEndomorphismNaturalityR8
