import Feit.RegularKernelAlgebraicActionR8
import Feit.BinaryInvolutionActionR8
import Feit.StandardUnitaryRegularMatrixR8
import Feit.UnitaryRegularRightArithmeticR8

/-! The actual regular GU field kernel acts algebraically through its
literal order-two graph subgroup. The SAME quadratic embedding and the
full corrected left matrix are retained; no finite Galois action is lifted
to an algebraic-closure coefficient action. -/
noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryKernelAlgebraicActionR8
open Matrix FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
open CenteredStandardUnitaryGroupR3 QuadraticFiniteFieldTraceOneR2
open UnitaryPreferredFieldQuotientR8
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F=p^f) (e : K→+*L)

abbrev kernel := (UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f).ker

include hq in
private theorem graph_square : (prime F K hquad p^f)*(prime F K hquad p^f)=1 := by
  have hh := pow_orderOf_eq_one (prime F K hquad p^f)
  rw [graph_order F K hquad p f hq,pow_two] at hh
  exact hh

include hq in
private theorem graph_ne_one : prime F K hquad p^f≠1 := by
  intro hh
  have ho := graph_order F K hquad p f hq
  rw [hh,orderOf_one] at ho
  omega

def graphPart : kernel F K hquad n p f→*Subgroup.zpowers (prime F K hquad p^f) where
  toFun x := ⟨x.val.right,(UnitaryRegularRightArithmeticR8.fieldProjection_eq_one_iff
    F K hquad n p f x.val).mp x.property⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def preferredAction : kernel F K hquad n p f→*MulAut (GeneralLinearGroup (Fin n) L) :=
  (BinaryInvolutionActionR8.action (prime F K hquad p^f)
    (graph_square F K hquad p f hq) (graph_ne_one F K hquad p f hq)
    (inverseTranspose (I:=Fin n) (K:=L))
    (by simpa only [pow_two] using MatrixPrimeFrobeniusR6.graph_square (Fin n) L)).comp
      (graphPart F K hquad n p f)

theorem preferredAction_apply (x : kernel F K hquad n p f) :
    preferredAction F K L hquad n p f hq x=
      if x.val.right=1 then 1 else inverseTranspose := rfl

include hq in
private theorem graph_ring : (prime F K hquad p^f).toRingEquiv=(sigma F K hquad).toRingEquiv := by
  letI : Finite K := finite_extension F K hquad
  apply RingEquiv.ext
  intro x
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f) x=sigma F K hquad x
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card,sigma_apply,hq]

theorem preferred_square (x : kernel F K hquad n p f) (g : standardGU F K hquad n) :
    unitEmbedding e (StandardUnitaryRegularActionR8.regularAction F K hquad n p x.val.right g).val=
      preferredAction F K L hquad n p f hq x (unitEmbedding e g.val) := by
  have hx := (graphPart F K hquad n p f x).property
  change x.val.right∈Subgroup.zpowers (prime F K hquad p^f) at hx
  rcases BinaryInvolutionActionR8.cases_mem (prime F K hquad p^f)
    (graph_square F K hquad p f hq) x.val.right hx with hb|hb
  · rw [preferredAction_apply,hb,if_pos rfl,map_one]
    rfl
  · rw [preferredAction_apply,hb,if_neg (graph_ne_one F K hquad p f hq)]
    change unitEmbedding e
      (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n
        (prime F K hquad p^f).toRingEquiv g).val=_
    rw [graph_ring F K hquad p f hq]
    change unitEmbedding e (coefficients (sigma F K hquad).toRingEquiv g.val)=_
    rw [←StandardGeneralUnitaryAutomorphismsR3.graph_eq_coefficients F K hquad n g]
    apply Units.ext
    rfl

def embedding : standardGU F K hquad n→*GeneralLinearGroup (Fin n) L :=
  (unitEmbedding e).comp (standardGU F K hquad n).subtype

def action : kernel F K hquad n p f→*MulAut (GeneralLinearGroup (Fin n) L) :=
  RegularKernelAlgebraicActionR8.action
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p) (kernel F K hquad n p f)
    (embedding F K L hquad n e) (preferredAction F K L hquad n p f hq)
    (preferred_square F K L hquad n p f hq e)

theorem action_apply (x : kernel F K hquad n p f) (g : GeneralLinearGroup (Fin n) L) :
    action F K L hquad n p f hq e x g=unitEmbedding e x.val.left.val*
      (if x.val.right=1 then g else inverseTranspose g)*(unitEmbedding e x.val.left.val)⁻¹ := by
  change unitEmbedding e x.val.left.val*preferredAction F K L hquad n p f hq x g*_=_
  rw [preferredAction_apply]
  split_ifs <;> rfl

theorem inclusion_square (x : kernel F K hquad n p f) (g : standardGU F K hquad n) :
    action F K L hquad n p f hq e x (unitEmbedding e g.val)=unitEmbedding e
      (StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p x.val g).val :=
  RegularKernelAlgebraicActionR8.inclusion_square _ _ _ _ _ x g

theorem action_regular (g : standardGU F K hquad n) :
    action F K L hquad n p f hq e
      ⟨StandardUnitaryRegularExtensionR8.regular F K hquad n p g,by
        change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f 1=1
        exact map_one _⟩=
        MulAut.conj (unitEmbedding e g.val) := by
  apply RegularKernelAlgebraicActionR8.action_regular
  rw [preferredAction_apply]
  exact if_pos rfl

end Feit.StandardUnitaryKernelAlgebraicActionR8
