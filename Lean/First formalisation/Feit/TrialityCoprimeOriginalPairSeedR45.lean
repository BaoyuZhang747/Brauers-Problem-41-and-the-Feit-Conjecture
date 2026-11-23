import Feit.E6O7OriginalLowerActionR45
import Feit.E6O8DualNormalizerR44
import Feit.RegularSemilinearExtensionR8
import Feit.CyclicAutomorphismAmbient
import Feit.GroupSchemeInnerEndR12

/-! Original triality T1-to-T2 pair seed. P is the literal algebraic-Levi
and whole rational-series stabilizer in the actual cyclic semidirect group.
The actual positive representative/closed image dictionary constructs the
lower action by the already checked shared factorization theorem. Inner
Levi points stabilize every character by their derived actual conjugation
action; the initial corrected word stabilizes the pair by the actual Levi
square and rational dual conjugacy. The precise dual quotient transport
and full centralizer containment then give the normal intersection.
Thus the three P/Levi clauses required by the retained normalization are
deductions, not supplied pair-membership or intersection conclusions.
Original chosen Levi/dual-series and positive representative applicability
remain explicit; no finite-point density or inverse scheme Frobenius. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityCoprimeOriginalPairSeedR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  (a0 : MulAut (fixedPoints k F))

def originalUpper : Ambient a0 →* MulAut (fixedPoints k F) :=
  RegularSemilinearExtensionR8.action (MonoidHom.id _) MulAut.conj
    (Subgroup.zpowers a0).subtype (Subgroup.zpowers a0).subtype
    Function.injective_id (fun _ _ => rfl) (fun _ _ => rfl)

theorem originalUpper_inl (n : fixedPoints k F) :
    originalUpper k G F a0 (SemidirectProduct.inl n)=MulAut.conj n :=
  RegularSemilinearExtensionR8.action_regular (MonoidHom.id _) MulAut.conj
    (Subgroup.zpowers a0).subtype (Subgroup.zpowers a0).subtype
    Function.injective_id (fun _ _ => rfl) (fun _ _ => rfl) n

variable {X : Type} [MulAction (Ambient a0) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient a0 → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F a0 a n).val=pointEnd k (representative a) n.val)

local notation "f" => fixedMap k (D.inclusion x) FL F hFL
local notation "lower" => E6O7OriginalLowerActionR45.lowerAction
  k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper

include hupper in
theorem lower_inner (m : fixedPoints k FL)
    (ha : (SemidirectProduct.inl (f m) : Ambient a0)∈MulAction.stabilizer (Ambient a0) x)
    (n : fixedPoints k FL) :
    lower ⟨SemidirectProduct.inl (f m),ha⟩ n=m*n*m⁻¹ := by
  apply fixedMap_injective k (D.inclusion x) FL F hFL
  have he := E6O7OriginalLowerActionR45.lower_equivariant
    k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper
    ⟨SemidirectProduct.inl (f m),ha⟩ n
  change f (lower ⟨SemidirectProduct.inl (f m),ha⟩ n)=
    originalUpper k G F a0 (SemidirectProduct.inl (f m)) (f n) at he
  rw [he,originalUpper_inl,map_mul,map_mul,map_inv]
  rfl

include himage in
theorem levi_point_mem (m : fixedPoints k FL)
    (hrep : representative (SemidirectProduct.inl (f m))=
      innerEnd k G (pointMap k (D.inclusion x) m.val)) :
    (SemidirectProduct.inl (f m) : Ambient a0)∈MulAction.stabilizer (Ambient a0) x := by
  apply levi_mem_of_automorphism_square k G D representative himage x
    (SemidirectProduct.inl (f m)) (innerHom k (D.group x) m.val)
  rw [hrep]
  exact (inner_natural k (D.inclusion x) m.val).symm

include himage hupper in
theorem levi_points_in_pair (series : Set (Irr (fixedPoints k FL)))
    (hrep : ∀ m : fixedPoints k FL,
      representative (SemidirectProduct.inl (f m))=innerEnd k G (pointMap k (D.inclusion x) m.val))
    (m : fixedPoints k FL) :
    (SemidirectProduct.inl (f m) : Ambient a0)∈pairStabilizer x lower series := by
  have ha := levi_point_mem k G F a0 D x representative himage FL hFL m (hrep m)
  apply (mem_pair_iff x lower series _).mpr
  refine ⟨ha,?_⟩
  intro chi
  have hc : Irr.automorphism (lower ⟨SemidirectProduct.inl (f m),ha⟩) chi=chi := by
    apply (Irr.automorphism_eq_self_iff _ chi).mpr
    intro n
    rw [lower_inner k G F a0 D x representative himage FL hFL hcomm hupper]
    exact chi.apply_conj n m
  rw [hc]

variable {TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient a0) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)

include himage hcov hrational in
theorem initial_word_in_pair (t : TD) (y0 : fixedPoints k F)
    (sigma : End G) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut a0⟩ : Ambient a0)=innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hdominant : (tauL ≫ D.inclusion x).hom.hom.left.ker=(D.inclusion x).hom.hom.left.ker)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut a0⟩ : Ambient a0)∈MulAction.stabilizer (Ambient a0) x,
      dualOperator ⟨⟨y0,generatorAut a0⟩,ha⟩ t=z*t*z⁻¹) :
    (⟨y0,generatorAut a0⟩ : Ambient a0)∈pairStabilizer x lower (series t) := by
  have ha : (⟨y0,generatorAut a0⟩ : Ambient a0)∈MulAction.stabilizer (Ambient a0) x := by
    apply levi_mem_of_square k G D representative himage x
      (⟨y0,generatorAut a0⟩ : Ambient a0) tauL
    · rw [hrep]
      exact hsquare.symm
    · exact hdominant
  exact mem_pair_of_dual_conjugacy x lower FD series dualOperator hcov hrational
    t (⟨y0,generatorAut a0⟩ : Ambient a0) ha z hz (hdual ha)

/-- Compatible actual normalizer quotients derive the remaining normal
intersection clause on this literal pair; no primal intersection is assumed. -/
theorem normal_pair_in_fixed_image (t : TD)
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype
      (pairStabilizer x lower (series t)) ⊤ →* Q)
    (hq : q.ker=(f).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype
        (pairStabilizer x lower (series t)) ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype
      (pairStabilizer x lower (series t)) ⊤, ∃ d : W,
      quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (n : fixedPoints k F)
    (hn : (SemidirectProduct.inl n : Ambient a0)∈pairStabilizer x lower (series t)) :
    n∈(f).range :=
  E6O8DualNormalizerR44.normal_pair_le (Subgroup.zpowers a0).subtype
    (pairStabilizer x lower (series t)) ⊤ (f).range q hq iDual Lstar t qstar hqstar
    quotientDual hfaithful hcentral htransport n (by trivial) hn

end Feit.TrialityCoprimeOriginalPairSeedR45
