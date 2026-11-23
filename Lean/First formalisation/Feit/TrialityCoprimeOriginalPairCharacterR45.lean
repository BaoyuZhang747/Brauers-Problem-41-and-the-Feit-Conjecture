import Feit.TrialityCoprimeOriginalPairSeedR45
import Feit.SignedGaloisOperatorFieldR7
import Feit.SelectorStabilizerGeometryR2

/-! The literal triality algebraic-Levi/series pair is the SAME original
Levi/theta pair inside the original chi-stabilizer cyclic ambient. The
chosen theta is retained; uniqueness of its signed DL preimage, universal
same-operator covariance and actual upper character invariance derive
its lower invariance. Conversely a fixed theta, universal series covariance
and disjointness of rational series derive whole-series stability. Hence
P is the actual theta-pair subgroup, not an unrelated larger normalizer.
Published signed-series bijection/covariance/partition inputs stay explicit;
no theta invariance, pair equality or original family conclusion is supplied. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityCoprimeOriginalPairCharacterR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 SelectorStabilizerGeometryR2

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  (a0 : MulAut (fixedPoints k F))

variable {X : Type} [MulAction (Ambient a0) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient a0 → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F a0 a n).val=pointEnd k (representative a) n.val)

local notation "f" => fixedMap k (D.inclusion x) FL F hFL
local notation "lower" => E6O7OriginalLowerActionR45.lowerAction
  k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper


theorem original_upper_fixed (chi : Irr (fixedPoints k F))
    (hchi : Irr.automorphism a0 chi=chi) (a : Ambient a0) :
    Irr.automorphism (originalUpper k G F a0 a) chi=chi := by
  have hc : a.right.val∈automorphisms chi :=
    (Subgroup.zpowers_le.mpr hchi) a.right.property
  have hi : MulAut.conj a.left∈automorphisms chi :=
    inner_le_automorphisms chi ⟨a.left,rfl⟩
  exact (automorphisms chi).mul_mem hi hc

variable {TD : Type} [Group TD] (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient a0) x → TD → TD)
  (hcov : ∀ a t beta, beta∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper a)
      beta∈series (dualOperator a t))

include hcov in
/-- Actual theta-fixed pair membership forces whole-series stability by
partition and covariance, without presuming a rational parameter equality. -/
theorem fixed_theta_in_series_pair
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (t : TD) (theta : Irr (fixedPoints k FL)) (htheta : theta∈series t)
    (a : MulAction.stabilizer (Ambient a0) x)
    (hfix : Irr.automorphism (lower a) theta=theta) :
    a.val∈pairStabilizer x lower (series t) := by
  have hm : theta∈series (dualOperator a t) := by
    have hh := (hcov a t theta).mp htheta
    rwa [hfix] at hh
  have hs := hpartition t (dualOperator a t) theta htheta hm
  apply (mem_pair_iff x lower (series t) a.val).mpr
  refine ⟨a.property,?_⟩
  intro beta
  have hh := hcov a t beta
  rwa [←hs] at hh

include hupper in
/-- The same signed operator and unique preimage force the original
lower character to be fixed by every element of the actual series pair. -/
theorem series_pair_fixes_theta
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure))
    (chi : Irr (fixedPoints k F)) (theta : Irr (fixedPoints k FL)) (t : TD) (s : ℕ)
    (hchi : Irr.automorphism a0 chi=chi) (htheta : theta∈series t)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^s*R theta.closureValue n : ℂ))
    (hunique : ∀ beta : Irr (fixedPoints k FL), beta∈series t →
      (∀ n, chi n=((-1 : cyclotomicClosure)^s*R beta.closureValue n : ℂ)) → beta=theta)
    (hR : ∀ (a : MulAction.stabilizer (Ambient a0) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism (lower a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F a0 a.val).symm n))
    (a : MulAction.stabilizer (Ambient a0) x)
    (ha : a.val∈pairStabilizer x lower (series t)) :
    Irr.automorphism (lower a) theta=theta := by
  obtain ⟨ha',hseries⟩ := (mem_pair_iff x lower (series t) a.val).mp ha
  have hm : Irr.automorphism (lower a) theta∈series t := (hseries theta).mp htheta
  apply hunique _ hm
  intro n
  have hu := congrArg (fun beta : Irr (fixedPoints k F) => beta n)
    (original_upper_fixed k G F a0 chi hchi a.val)
  rw [Irr.automorphism_apply] at hu
  calc
    chi n=chi ((originalUpper k G F a0 a.val).symm n) := hu.symm
    _=((-1 : cyclotomicClosure)^s*R theta.closureValue
        ((originalUpper k G F a0 a.val).symm n) : ℂ) := heq _
    _=((-1 : cyclotomicClosure)^s*
        R (Irr.automorphism (lower a) theta).closureValue n : ℂ) := by
      exact congrArg (fun u : cyclotomicClosure =>
        (((-1 : cyclotomicClosure)^s*u : cyclotomicClosure) : ℂ))
          (hR a theta htheta n).symm

include hcov hupper in
/-- The original U=N_A(L,theta) is identified with the constructed
algebraic-Levi/series pair using actual characters and source partition. -/
theorem original_theta_pair_equality
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure))
    (chi : Irr (fixedPoints k F)) (theta : Irr (fixedPoints k FL)) (t : TD) (s : ℕ)
    (hchi : Irr.automorphism a0 chi=chi) (htheta : theta∈series t)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^s*R theta.closureValue n : ℂ))
    (hunique : ∀ beta : Irr (fixedPoints k FL), beta∈series t →
      (∀ n, chi n=((-1 : cyclotomicClosure)^s*R beta.closureValue n : ℂ)) → beta=theta)
    (hR : ∀ (a : MulAction.stabilizer (Ambient a0) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism (lower a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F a0 a.val).symm n)) :
    pairStabilizer x lower (series t)=
      ((automorphisms theta).comap lower).map (MulAction.stabilizer (Ambient a0) x).subtype := by
  ext a
  constructor
  · intro ha
    have hl := pair_le_levi x lower (series t) ha
    refine ⟨⟨a,hl⟩,?_,rfl⟩
    exact series_pair_fixes_theta k G F a0 D x representative himage FL hFL hcomm hupper
      series R chi theta t s hchi htheta heq hunique hR ⟨a,hl⟩ ha
  · rintro ⟨a,ha,rfl⟩
    exact fixed_theta_in_series_pair k G F a0 D x representative himage FL hFL hcomm hupper
      series dualOperator hcov hpartition t theta htheta a ha

end Feit.TrialityCoprimeOriginalPairCharacterR45
