import Feit.B3LinearOriginalBlockRelationsR49
import Feit.B3LinearOriginalCrossedBasisR49
import Feit.B3LinearOriginalShapeStabilityR49
import Feit.B3LinearOriginalShapeSourceR48

/-! Construct the selected RawShape from the WHOLE literal HL basis and
A2 matrix-product dictionary. The actual full commutant is used with the
identity algebra equivalence; span/directness and restricted HL relations
are derived. The seminormal basis is the precise established A2 source on
the same selected module, not a constituent or field outcome. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3LinearOriginalSelectedShapeR49
open Representation StandardMatrixProductCornerR2 B3LinearOriginalBlockSelectionR49
open B3LinearOriginalProjectorR46 B3LinearOriginalBlockRelationsR49
open B3LinearOriginalShapeSourceR48 HeckeBlockCorrectionR14 B3LinearCrossedOperatorsR46

section General
variable {K G V I : Type*} [Field K] [CharZero K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (eta : MatrixProduct (K:=K) n →ₐ[K] IntertwiningMap rho rho) (i : I)
local instance endRing : Ring (IntertwiningMap rho rho) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap rho rho)),
    (inferInstance : AddCommGroup (IntertwiningMap rho rho)) with
    intCast := fun z => z • (1 : IntertwiningMap rho rho)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }
local notation "p" => shapeProjector n rho eta i
local notation "Rp" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (shapeProjector n rho eta i))
local instance selectedAdd : AddCommGroup ↥(p).range.toSubmodule :=
  Submodule.addCommGroup (p).range.toSubmodule
local instance selectedModule : Module K ↥(p).range.toSubmodule :=
  Submodule.module (p).range.toSubmodule
local instance selectedRing : Ring (IntertwiningMap Rp Rp) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap Rp Rp)),
    (inferInstance : AddCommGroup (IntertwiningMap Rp Rp)) with
    intCast := fun z => z • (1 : IntertwiningMap Rp Rp)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }

def wholeUnit (u : (MatrixProduct (K:=K) n)ˣ) : (IntertwiningMap rho rho)ˣ :=
  Units.map eta.toMonoidHom u

theorem matrix_commutes (u : (MatrixProduct (K:=K) n)ˣ) :
    Commute p (wholeUnit n rho eta u : IntertwiningMap rho rho) :=
  (shape_left n rho eta i u.val).trans (shape_right n rho eta i u.val).symm

def factorUnit (u : (MatrixProduct (K:=K) n)ˣ) : (Matrix (n i) (n i) K)ˣ :=
  Units.map (Pi.evalMonoidHom (fun j => Matrix (n j) (n j) K) i) u

theorem selected_matrix_unit (u : (MatrixProduct (K:=K) n)ˣ) :
    selectedJ n rho eta i (wholeUnit n rho eta u) (matrix_commutes n rho eta i u) =
      Units.map (selectedEta n rho eta i).toMonoidHom (factorUnit n i u) := by
  apply Units.ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((selectedJ n rho eta i (wholeUnit n rho eta u)
    (matrix_commutes n rho eta i u)).val x : V)=
      (selectedEta n rho eta i (u.val i) x : V)
  rw [selectedJ_apply,selectedEta_apply]
  change (eta u.val) (x : V) = (eta (Pi.single i (u.val i))) (x : V)
  have hv := congrArg (fun T : IntertwiningMap rho rho => T (x : V))
    (shape_right n rho eta i u.val)
  simpa only [IntertwiningMap.mul_apply,projector_on_range] using hv

variable (aH bH : (MatrixProduct (K:=K) n)ˣ) (j : (IntertwiningMap rho rho)ˣ)
local notation "a" => wholeUnit n rho eta aH
local notation "b" => wholeUnit n rho eta bH
variable
  (basisH : Module.Basis (Fin 6) K (MatrixProduct (K:=K) n))
  (hH : ∀ k, eta (basisH k)=word
    (wholeUnit n rho eta aH : IntertwiningMap rho rho)
    (wholeUnit n rho eta bH : IntertwiningMap rho rho) k)
  (basisA : Module.Basis (Fin 6 × Bool) K (IntertwiningMap rho rho))
  (hHL : ∀ l, basisA l=eta (basisH l.1)*(if l.2 then (j : IntertwiningMap rho rho) else 1))
  (hbraid : wholeUnit n rho eta aH*wholeUnit n rho eta bH*wholeUnit n rho eta aH =
    wholeUnit n rho eta bH*wholeUnit n rho eta aH*wholeUnit n rho eta bH)
  (hja : j*wholeUnit n rho eta aH=wholeUnit n rho eta bH*j)
  (hjb : j*wholeUnit n rho eta bH=wholeUnit n rho eta aH*j)

include hH in
theorem whole_matrix_words (X : MatrixProduct (K:=K) n) :
    eta X=∑ k, basisH.repr X k • word (a : IntertwiningMap rho rho) (b : IntertwiningMap rho rho) k := by
  conv_lhs => rw [← basisH.sum_repr X]
  simp only [map_sum,map_smul,hH]

include hH hbraid hja hjb in
theorem original_shape_stable : Commute p (j : IntertwiningMap rho rho) :=
  B3LinearOriginalShapeStabilityR49.shape_commutes_crossed a b j hbraid hja hjb
    p (fun k => basisH.repr (Pi.single i (1 : Matrix (n i) (n i) K)) k)
    (whole_matrix_words n rho eta aH bH basisH hH _)
    (matrix_commutes n rho eta i aH) (matrix_commutes n rho eta i bH)

end General

section Complex
variable {G V I : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation ℂ G V)
  (eta : MatrixProduct (K:=ℂ) n →ₐ[ℂ] IntertwiningMap rho rho) (i : I)
local instance complexEndRing : Ring (IntertwiningMap rho rho) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap rho rho)),
    (inferInstance : AddCommGroup (IntertwiningMap rho rho)) with
    intCast := fun z => z • (1 : IntertwiningMap rho rho)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }
local notation "p" => shapeProjector n rho eta i
local notation "Rp" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (shapeProjector n rho eta i))
local instance complexSelectedAdd : AddCommGroup ↥(p).range.toSubmodule :=
  Submodule.addCommGroup (p).range.toSubmodule
local instance complexSelectedModule : Module ℂ ↥(p).range.toSubmodule :=
  Submodule.module (p).range.toSubmodule
local instance complexSelectedRing : Ring (IntertwiningMap Rp Rp) := fast_instance%
  { (inferInstance : Semiring (IntertwiningMap Rp Rp)),
    (inferInstance : AddCommGroup (IntertwiningMap Rp Rp)) with
    intCast := fun z => z • (1 : IntertwiningMap Rp Rp)
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc := negSucc_zsmul _ }

variable (aH bH : (MatrixProduct (K:=ℂ) n)ˣ) (j : (IntertwiningMap rho rho)ˣ)
local notation "a" => wholeUnit n rho eta aH
local notation "b" => wholeUnit n rho eta bH
variable
  (basisH : Module.Basis (Fin 6) ℂ (MatrixProduct (K:=ℂ) n))
  (hH : ∀ k, eta (basisH k)=word
    (wholeUnit n rho eta aH : IntertwiningMap rho rho)
    (wholeUnit n rho eta bH : IntertwiningMap rho rho) k)
  (basisA : Module.Basis (Fin 6 × Bool) ℂ (IntertwiningMap rho rho))
  (hHL : ∀ l, basisA l=eta (basisH l.1)*(if l.2 then (j : IntertwiningMap rho rho) else 1))
  (hbraid : wholeUnit n rho eta aH*wholeUnit n rho eta bH*wholeUnit n rho eta aH =
    wholeUnit n rho eta bH*wholeUnit n rho eta aH*wholeUnit n rho eta bH)
  (hja : j*wholeUnit n rho eta aH=wholeUnit n rho eta bH*j)
  (hjb : j*wholeUnit n rho eta bH=wholeUnit n rho eta aH*j)

local notation "ha" => matrix_commutes n rho eta i aH
local notation "hb" => matrix_commutes n rho eta i bH
local notation "hj" => original_shape_stable n rho eta i aH bH j basisH hH hbraid hja hjb
local notation "sa" => selectedJ n rho eta i a ha
local notation "sb" => selectedJ n rho eta i b hb
local notation "sj" => selectedJ n rho eta i j hj

variable {Tab : Type*} (shape : Fin 3) (q : ℂ) (hq : q ≠ 0) (idx : n i)
  (basis : Module.Basis Tab ℂ ↥(shapeProjector n rho eta i).range.toSubmodule)
  (labels : Tab → Equiv.Perm (Fin 3))

def originalSelectedShape
    (hMurphy : ∀ s k, actionMap Rp (AlgHom.id ℂ (IntertwiningMap Rp Rp))
      (B3LinearA2FullTwistR46.murphy (sa : IntertwiningMap Rp Rp) (sb : IntertwiningMap Rp Rp) k)
      (basis s)=q^((k.val : ℤ)+B3LinearA2FullTwistR46.content shape (labels s k)) • basis s)
    (hJ2 : (j : IntertwiningMap rho rho)^2=q^6 • 1)
    (t : ℂ) (ht : t ≠ 0) (ht2 : t^2=q^residualExponent shape) :
    RawShape (A:=IntertwiningMap Rp Rp) (n:=n i) (Tab:=Tab) Rp shape q where
  alpha := AlgEquiv.refl
  eta := selectedEta n rho eta i
  i := idx
  «a» := sa
  «b» := sb
  j := sj
  braid := selected_braid n rho eta i a b ha hb hbraid
  ja := selected_cross_left n rho eta i a b j ha hb hj hja
  jb := selected_cross_right n rho eta i a b j ha hb hj hjb
  words M := ⟨fun k => basisH.repr (Pi.single i M) k,
    selected_matrix_words n rho eta i a b ha hb M _
      (whole_matrix_words n rho eta aH bH basisH hH _)⟩
  D := factorUnit n i aH * factorUnit n i bH * factorUnit n i aH
  longest := by
    change Units.map (selectedEta n rho eta i).toMonoidHom _=sa*sb*sa
    simp only [selected_matrix_unit,map_mul]
  span := selected_span n rho eta i j hj
    (B3LinearOriginalCrossedBasisR49.whole_span eta j.val basisH basisA hHL)
  independent := selected_independent n rho eta i j hj
    (B3LinearOriginalCrossedBasisR49.whole_independent eta j.val basisH basisA hHL)
  q_nonzero := hq
  basis := basis
  labels := labels
  murphy := hMurphy
  J_square := selected_square n rho eta i j hj (q^6) hJ2
  t := t
  t_nonzero := ht
  t_square := ht2

set_option pp.maxSteps 20000 in
#check original_shape_stable
set_option pp.maxSteps 20000 in
#check originalSelectedShape
end Complex
end Feit.B3LinearOriginalSelectedShapeR49
