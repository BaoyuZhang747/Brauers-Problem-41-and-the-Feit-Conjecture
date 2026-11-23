import Feit.RepresentationNestedRangeR15
import Feit.MatrixProductStableBlockR30

/-! Select a central A2 shape inside the WHOLE original crossed commutant.
The precise HL source is its whole H+HJ spanning/directness dictionary. The
literal range corner then constructs the matrix inclusion and crossed unit
and derives their spanning/directness on that selected range. A selected
commutant decomposition is not a source premise. Rational whole-source
existence is a separate scalar-descent application. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalBlockSelectionR49
open Representation RepresentationLiteralRangeCornerR14 RepresentationNestedRangeR15
open StandardMatrixProductCornerR2 MatrixProductStableBlockR30

variable {K G V I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I]
  (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (eta : MatrixProduct (K:=K) n →ₐ[K] IntertwiningMap rho rho) (i : I)

abbrev shapeProjector : IntertwiningMap rho rho := eta (Pi.single i (1 : Matrix (n i) (n i) K))

theorem shape_idempotent : IsIdempotentElem (shapeProjector n rho eta i) := by
  change eta _ * eta _=eta _
  rw [← map_mul,single_one_mul]
  simp only [Pi.single_eq_same]

theorem shape_left (X : MatrixProduct (K:=K) n) :
    shapeProjector n rho eta i * eta X=eta (Pi.single i (X i)) := by
  rw [← map_mul,single_one_mul]

theorem shape_right (X : MatrixProduct (K:=K) n) :
    eta X * shapeProjector n rho eta i=eta (Pi.single i (X i)) := by
  rw [← map_mul]
  apply congrArg eta
  funext a
  by_cases h : a=i
  · subst a; simp
  · simp [h,Ne.symm h]

theorem single_support (M : Matrix (n i) (n i) K) :
    shapeProjector n rho eta i * eta (Pi.single i M)=eta (Pi.single i M) ∧
    eta (Pi.single i M) * shapeProjector n rho eta i=eta (Pi.single i M) := by
  constructor
  · rw [shape_left,Pi.single_eq_same]
  · rw [shape_right,Pi.single_eq_same]

local notation "p" => shapeProjector n rho eta i
local notation "hp" => shape_idempotent n rho eta i
local notation "Rp" => Subrepresentation.toRepresentation
  (IntertwiningMap.range rho rho (shapeProjector n rho eta i))

local instance selectedAdd : AddCommGroup ↥(p).range.toSubmodule :=
  Submodule.addCommGroup (p).range.toSubmodule
local instance selectedModule : Module K ↥(p).range.toSubmodule :=
  Submodule.module (p).range.toSubmodule

def matrixOperator (M : Matrix (n i) (n i) K) : IntertwiningMap Rp Rp :=
  localOperator rho p (eta (Pi.single i M)) hp
    (single_support n rho eta i M).1 (single_support n rho eta i M).2

theorem matrixOperator_apply (M : Matrix (n i) (n i) K) (x : ↥(p).range.toSubmodule) :
    (matrixOperator n rho eta i M x : V)=eta (Pi.single i M) (x : V) :=
  localOperator_apply rho p (eta (Pi.single i M)) hp
    (single_support n rho eta i M).1 (single_support n rho eta i M).2 x

theorem projector_on_range (x : ↥(p).range.toSubmodule) : p (x : V)=(x : V) := by
  obtain ⟨v,hv⟩ := x.property
  rw [← hv]
  exact congrArg (fun T : IntertwiningMap rho rho => T v) (hp).eq

def selectedEta : Matrix (n i) (n i) K →ₐ[K] IntertwiningMap Rp Rp where
  toFun := matrixOperator n rho eta i
  map_zero' := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (matrixOperator n rho eta i 0 x : V)=0
    rw [matrixOperator_apply]
    simp
  map_one' := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (matrixOperator_apply n rho eta i 1 x).trans (projector_on_range n rho eta i x)
  map_add' M N := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (matrixOperator n rho eta i (M+N) x : V)=
      (matrixOperator n rho eta i M x : V)+(matrixOperator n rho eta i N x : V)
    rw [matrixOperator_apply,matrixOperator_apply,matrixOperator_apply,single_add,map_add]
    rfl
  map_mul' M N := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (matrixOperator n rho eta i (M*N) x : V)=
      (matrixOperator n rho eta i M (matrixOperator n rho eta i N x) : V)
    rw [matrixOperator_apply,matrixOperator_apply,matrixOperator_apply,single_mul,map_mul]
    rfl
  commutes' c := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (matrixOperator n rho eta i (algebraMap K (Matrix (n i) (n i) K) c) x : V)=c • (x : V)
    rw [matrixOperator_apply,Algebra.algebraMap_eq_smul_one,MatrixProductStableBlockR30.single_smul,map_smul]
    change c • p (x : V)=c • (x : V)
    rw [projector_on_range]

theorem selectedEta_apply (M : Matrix (n i) (n i) K) (x : ↥(p).range.toSubmodule) :
    (selectedEta n rho eta i M x : V)=eta (Pi.single i M) (x : V) :=
  matrixOperator_apply n rho eta i M x

variable (J : (IntertwiningMap rho rho)ˣ) (hJ : Commute (shapeProjector n rho eta i) (J : IntertwiningMap rho rho))

private def crossedCorner : (hp).Cornerˣ where
  val := ⟨p * (J : IntertwiningMap rho rho), (Subsemigroup.mem_corner_iff hp).mpr ⟨by
    rw [← mul_assoc,(hp).eq], by rw [mul_assoc,← hJ.eq,← mul_assoc,(hp).eq]⟩⟩
  inv := ⟨p * (↑J⁻¹ : IntertwiningMap rho rho), (Subsemigroup.mem_corner_iff hp).mpr ⟨by
    rw [← mul_assoc,(hp).eq], by rw [mul_assoc,← hJ.units_inv_right.eq,← mul_assoc,(hp).eq]⟩⟩
  val_inv := by
    apply Subtype.ext
    change (p * (J : IntertwiningMap rho rho)) * (p * (↑J⁻¹ : IntertwiningMap rho rho))=p
    rw [mul_assoc,← mul_assoc (J : IntertwiningMap rho rho),← hJ.eq,
      mul_assoc p (J : IntertwiningMap rho rho),J.mul_inv,mul_one,(hp).eq]
  inv_val := by
    apply Subtype.ext
    change (p * (↑J⁻¹ : IntertwiningMap rho rho)) * (p * (J : IntertwiningMap rho rho))=p
    rw [mul_assoc,← mul_assoc (↑J⁻¹ : IntertwiningMap rho rho),← hJ.units_inv_right.eq,
      mul_assoc p (↑J⁻¹ : IntertwiningMap rho rho),J.inv_mul,mul_one,(hp).eq]

def selectedJ : (IntertwiningMap Rp Rp)ˣ :=
  Units.map (cornerEquiv rho p hp).symm.toMonoidHom (crossedCorner n rho eta i J hJ)

theorem selectedJ_apply (x : ↥(p).range.toSubmodule) :
    ((selectedJ n rho eta i J hJ : IntertwiningMap Rp Rp) x : V)=J.val (x : V) := by
  have hv := cornerEquiv_symm_apply rho p hp (crossedCorner n rho eta i J hJ).val x
  change ((selectedJ n rho eta i J hJ : IntertwiningMap Rp Rp) x : V)=_
  refine hv.trans ?_
  change p (J.val (x : V))=J.val (x : V)
  have hc := congrArg (fun T : IntertwiningMap rho rho => T (x : V)) hJ.eq
  exact hc.trans (congrArg J.val (projector_on_range n rho eta i x))

include hJ in
theorem selected_span
    (hspan : ∀ T : IntertwiningMap rho rho, ∃ X Y : MatrixProduct (K:=K) n,
      T=eta X+eta Y*(J : IntertwiningMap rho rho))
    (T : IntertwiningMap Rp Rp) :
    ∃ M N : Matrix (n i) (n i) K,
      T=selectedEta n rho eta i M+selectedEta n rho eta i N*(selectedJ n rho eta i J hJ : IntertwiningMap Rp Rp) := by
  let z := cornerEquiv rho p hp T
  obtain ⟨X,Y,hXY⟩ := hspan z.val
  have hz := ((Subsemigroup.mem_corner_iff hp).mp z.property).1
  have hfull : z.val=eta (Pi.single i (X i))+eta (Pi.single i (Y i))*(J : IntertwiningMap rho rho) := by
    calc
      z.val=p*z.val := hz.symm
      _=_ := by rw [hXY,mul_add,← mul_assoc,shape_left,shape_left]
  refine ⟨X i,Y i,?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx := cornerEquiv_symm_apply rho p hp z x
  rw [RingEquiv.symm_apply_apply] at hx
  change (T x : V)=(selectedEta n rho eta i (X i) x : V)+
    (selectedEta n rho eta i (Y i) ((selectedJ n rho eta i J hJ : IntertwiningMap Rp Rp) x) : V)
  rw [hx,hfull,selectedEta_apply,selectedEta_apply,selectedJ_apply]
  rfl

include hJ in
theorem selected_independent
    (hind : ∀ X Y : MatrixProduct (K:=K) n,
      eta X+eta Y*(J : IntertwiningMap rho rho)=0 → X=0 ∧ Y=0)
    (M N : Matrix (n i) (n i) K)
    (h : selectedEta n rho eta i M+selectedEta n rho eta i N*
      (selectedJ n rho eta i J hJ : IntertwiningMap Rp Rp)=0) : M=0 ∧ N=0 := by
  have hwhole : eta (Pi.single i M)+eta (Pi.single i N)*(J : IntertwiningMap rho rho)=0 := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    let x : ↥(p).range.toSubmodule := ⟨p v,v,rfl⟩
    have hx := congrArg (fun T : IntertwiningMap Rp Rp => (T x : V)) h
    change (selectedEta n rho eta i M x : V)+
      (selectedEta n rho eta i N ((selectedJ n rho eta i J hJ : IntertwiningMap Rp Rp) x) : V)=0 at hx
    rw [selectedEta_apply,selectedEta_apply,selectedJ_apply] at hx
    change eta (Pi.single i M) (p v)+eta (Pi.single i N) (J.val (p v))=0 at hx
    have hm := congrArg (fun T : IntertwiningMap rho rho => T v) (single_support n rho eta i M).2
    have hn := congrArg (fun T : IntertwiningMap rho rho => T (J.val v)) (single_support n rho eta i N).2
    have hj := congrArg (fun T : IntertwiningMap rho rho => T v) hJ.eq.symm
    change eta (Pi.single i M) (p v)=eta (Pi.single i M) v at hm
    change eta (Pi.single i N) (p (J.val v))=eta (Pi.single i N) (J.val v) at hn
    change J.val (p v)=p (J.val v) at hj
    change eta (Pi.single i M) v+eta (Pi.single i N) (J.val v)=0
    rw [hm,hj,hn] at hx
    exact hx
  obtain ⟨hM,hN⟩ := hind _ _ hwhole
  constructor
  · simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun hM i
  · simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun hN i

set_option pp.maxSteps 20000 in
#check selectedEta
set_option pp.maxSteps 20000 in
#check selected_span
set_option pp.maxSteps 20000 in
#check selected_independent
end Feit.B3LinearOriginalBlockSelectionR49
