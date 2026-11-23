import Feit.EvenDOriginalCommonBranchR46

/-! The original normal-only BDR producer returns its chosen lower character
in the literal semidirect normal subgroup. This adapter returns to S/M
coordinates and fills the common-branch record from that prior constructed
output. It is an intermediate adapter; the raw producer invocation is kept
in its caller, never relabelled as cited background. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalBranchFromNormalR47
open VirtualFiberProduct EvenDOriginalBranchEmbeddingR46 EvenDOriginalCommonBranchR46
open VirtualDiagonalCentralizer

variable {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
  (a : B →* MulAut S) (M0 : Subgroup S) (b : B →* MulAut M0)
  (hab : ∀ z m, (b z m : S)=a z m)

local notation "N0" => EvenDOriginalAmbientFibreR44.normal a
local notation "L0" => EvenDOriginalAmbientFibreR44.lower a M0 b hab
local notation "ne" => EvenDOriginalAmbientFibreR44.normalEquiv a
local notation "me" => EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M0 b hab

def originalOperator
    (R0 : ((N0).subgroupOf L0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (N0 → cyclotomicClosure)) :
    (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure) where
  toFun f g := R0 (fun m => f ((me).symm m)) (ne g)
  map_add' f g := by
    funext n
    change R0 ((fun m => f ((me).symm m))+(fun m => g ((me).symm m))) (ne n)=_
    rw [map_add]
    rfl
  map_smul' z f := by
    funext n
    change R0 (z • (fun m => f ((me).symm m))) (ne n)=_
    rw [map_smul]
    rfl

def originalSeries (E0 : Set (Irr ((N0).subgroupOf L0))) : Set (Irr M0) :=
  pullbackIrr me '' E0

local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

theorem branch_from_original_normal_output
    (chi : Irr S) (hchi : ∀ z g, chi (a z g)=chi g)
    (H : Subgroup (fullAmbient chi)) (M : Subgroup S) (c : S)
    (hConj : M0.map (MulAut.conj c).toMonoidHom=M)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)
    (hLH : (L0).map (embedding a chi hchi c) ≤ H)
    (R0 : ((N0).subgroupOf L0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (N0 → cyclotomicClosure))
    (E0 : Set (Irr ((N0).subgroupOf L0)))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (E : Set (Irr M)) (s0 s : ℕ)
    (hSign : (-1 : cyclotomicClosure)^s0=(-1 : cyclotomicClosure)^s)
    (hSeries : ∀ beta : Irr M0, beta ∈ originalSeries a M0 b hab E0 →
      pullbackIrr (EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 M c hConj).symm beta ∈ E)
    (hCovariance : ∀ beta : Irr M0, beta ∈ originalSeries a M0 b hab E0 → ∀ g : S,
      R (fun m => beta.closureValue
        ((EvenDOriginalConjugatedSeriesR46.lowerConjugation M0 M c hConj).symm m)) g=
      originalOperator a M0 b hab R0 beta.closureValue (c⁻¹*g*c))
    (theta : Irr ((N0).subgroupOf L0)) (htheta : theta ∈ E0)
    (hsigned : ∀ n, EvenDOriginalVirtualMatchedR44.upper a chi n=
      ((-1 : cyclotomicClosure)^s0 * R0 theta.closureValue n : ℂ))
    (v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N0 L0))
    (hvalues : ∀ z, VirtualCharacter.character v z ∈ theta.field)
    (hpair : characterInnerProduct
      (fun x : N0 × (N0).subgroupOf L0 => VirtualCharacter.character v
        (normalProductInclusion N0 L0 x))
      (fun x => EvenDOriginalVirtualMatchedR44.upper a chi x.1 * star (theta x.2))=1) :
    ∃ P : Branch chi H M R E s B,
      lower chi H M R E s P=(L0).map (embedding a chi hchi c) := by
  let theta0 := pullbackIrr me theta
  have hback : pullbackIrr (me).symm theta0=theta := by
    apply Irr.ext
    intro m
    simp only [theta0,pullbackIrr_apply,MulEquiv.apply_symm_apply]
  have hcl : (fun m => theta0.closureValue ((me).symm m))=theta.closureValue := by
    funext m
    change (pullbackIrr me theta).closureValue ((me).symm m)=_
    rw [CentralInflationTransportR34.pullback_closureValue,MulEquiv.apply_symm_apply]
  have hOriginal : ∀ g, chi g=((-1 : cyclotomicClosure)^s0 *
      originalOperator a M0 b hab R0 theta0.closureValue g : ℂ) := by
    intro g
    change chi g=((-1 : cyclotomicClosure)^s0 *
      R0 (fun m => theta0.closureValue ((me).symm m)) (ne g) : ℂ)
    rw [hcl]
    simpa only [EvenDOriginalVirtualMatchedR44.upper,pullbackIrr_apply,
      MulEquiv.symm_apply_apply] using hsigned (ne g)
  let P : Branch chi H M R E s B := {
    a:=a, M0:=M0, b:=b, hab:=hab, hchi:=hchi, c:=c, hConj:=hConj,
    houter:=houter, hLH:=hLH, R0:=originalOperator a M0 b hab R0,
    E0:=originalSeries a M0 b hab E0, theta0:=theta0, hTheta:=⟨theta,htheta,rfl⟩,
    s0:=s0, hSign:=hSign, hSeries:=hSeries, hCovariance:=hCovariance,
    hOriginal:=hOriginal, virtual:=v,
    values:=by rw [hback]; exact hvalues,
    pairing:=by rw [hback]; exact hpair }
  exact ⟨P,rfl⟩

end Feit.EvenDOriginalBranchFromNormalR47
