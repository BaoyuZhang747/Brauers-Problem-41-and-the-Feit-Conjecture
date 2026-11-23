import Feit.MatrixGraphFrobeniusRootsR6
import Feit.FixedFrobeniusRestrictionR6

/-! The genuine standard Frobenius-fixed matrix groups and their graph/field
actions. In the unitary group graph equals the fth coefficient Frobenius. -/
noncomputable section
namespace Feit.MatrixFrobeniusFixedActionsR6
open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open LangFixedTransporterR3 FixedFrobeniusRestrictionR6

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem coefficient_commute (f k : ℕ) :
    Commute (coefficientFrobenius I L p f) (coefficientFrobenius I L p k) := by
  change coefficientFrobenius I L p f*coefficientFrobenius I L p k=
    coefficientFrobenius I L p k*coefficientFrobenius I L p f
  rw [←coefficient_add,←coefficient_add,Nat.add_comm]

theorem unitary_coefficient_commute (f k : ℕ) :
    Commute (unitaryRoot I L p f) (coefficientFrobenius I L p k) :=
  (graph_commute I L p k).mul_left (coefficient_commute I L p f k)

theorem unitary_graph_commute (f : ℕ) :
    Commute (unitaryRoot I L p f) (inverseTranspose (I:=I) (K:=L)) :=
  (Commute.refl inverseTranspose).mul_left (graph_commute I L p f).symm

abbrev linearFixed (f : ℕ) := fixedSubgroup (coefficientFrobenius I L p f)
abbrev unitaryFixed (f : ℕ) := fixedSubgroup (unitaryRoot I L p f)

def linearField (f k : ℕ) : MulAut (linearFixed I L p f) :=
  restriction _ _ (coefficient_commute I L p f k)

def linearGraph (f : ℕ) : MulAut (linearFixed I L p f) :=
  restriction _ _ (graph_commute I L p f).symm

def unitaryField (f k : ℕ) : MulAut (unitaryFixed I L p f) :=
  restriction _ _ (unitary_coefficient_commute I L p f k)

def unitaryGraph (f : ℕ) : MulAut (unitaryFixed I L p f) :=
  restriction _ _ (unitary_graph_commute I L p f)

def linearRootOnFixed (f d k : ℕ) : MulAut (linearFixed I L p f) :=
  linearGraph I L p f^d*linearField I L p f k

def unitaryRootOnFixed (f k : ℕ) : MulAut (unitaryFixed I L p f) :=
  unitaryGraph I L p f*unitaryField I L p f k

theorem graph_eq_coefficient (f : ℕ) (g : unitaryFixed I L p f) :
    inverseTranspose g.val=coefficientFrobenius I L p f g.val := by
  calc
    inverseTranspose g.val = inverseTranspose (unitaryRoot I L p f g.val) :=
      congrArg inverseTranspose g.property.symm
    _ = coefficientFrobenius I L p f g.val := by apply Units.ext; rfl

theorem unitaryGraph_eq_field (f : ℕ) : unitaryGraph I L p f=unitaryField I L p f f := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  exact graph_eq_coefficient I L p f g

theorem linearField_prime_power (f r : ℕ) :
    (linearField I L p f 1)^r=linearField I L p f r := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  unfold linearField
  rw [restriction_power_val,prime_power]
  rfl

theorem unitaryField_prime_power (f r : ℕ) :
    (unitaryField I L p f 1)^r=unitaryField I L p f r := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  unfold unitaryField
  rw [restriction_power_val,prime_power]
  rfl

theorem linearField_period (f : ℕ) : (linearField I L p f 1)^f=1 := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  unfold linearField
  rw [restriction_power_val,prime_power]
  exact g.property

theorem linearGraph_square (f : ℕ) : (linearGraph I L p f)^2=1 := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  unfold linearGraph
  rw [restriction_power_val,graph_square]
  rfl

theorem unitary_square (f : ℕ) :
    (unitaryRoot I L p f)^2=coefficientFrobenius I L p (2*f) := by
  unfold unitaryRoot
  rw [(graph_commute I L p f).mul_pow,graph_square,one_mul,coefficient_power,Nat.mul_comm f 2]

theorem unitaryField_period (f : ℕ) : (unitaryField I L p f 1)^(2*f)=1 := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  unfold unitaryField
  rw [restriction_power_val,prime_power,←unitary_square]
  change unitaryRoot I L p f (unitaryRoot I L p f g.val)=g.val
  have hg : unitaryRoot I L p f g.val=g.val := g.property
  rw [hg,hg]

theorem unitaryRootOnFixed_eq_field (f k : ℕ) :
    unitaryRootOnFixed I L p f k=unitaryField I L p f (f+k) := by
  rw [unitaryRootOnFixed,unitaryGraph_eq_field]
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  change coefficientFrobenius I L p f (coefficientFrobenius I L p k g.val)=
    coefficientFrobenius I L p (f+k) g.val
  exact congrArg (fun a : MulAut (Matrix I I L)ˣ => a g.val) (coefficient_add I L p f k).symm

theorem unitaryRootOnFixed_normalized (f k r : ℕ) (hkr : k*r=f) :
    unitaryRootOnFixed I L p f k=unitaryField I L p f (k*(r+1)) := by
  rw [unitaryRootOnFixed_eq_field,Nat.mul_add,Nat.mul_one,hkr]

theorem unitaryRootOnFixed_val (f k : ℕ) (g : unitaryFixed I L p f) :
    (unitaryRootOnFixed I L p f k g).val=unitaryRoot I L p k g.val := rfl

theorem linearRootOnFixed_val (f d k : ℕ) (g : linearFixed I L p f) :
    (linearRootOnFixed I L p f d k g).val=linearRoot I L p d k g.val := by
  change (((linearGraph I L p f)^d) (linearField I L p f k g)).val=_
  unfold linearGraph
  rw [restriction_power_val]
  rfl

end Feit.MatrixFrobeniusFixedActionsR6
