import Feit.SpecialLinearCorrectedGraphR6
import Mathlib.Algebra.CharP.Algebra

/-! Literal polynomial prime-power, graph and permutation operations on SL
over every commutative test algebra, including the zero algebra. Frobenius
is only an endomorphism here; no inverse on arbitrary test algebras is chosen. -/
noncomputable section
open Matrix
namespace Feit.SpecialLinearPolynomialActionsR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p]

def scalarPower (r : ℕ) (A : Type u) [CommRing A] [Algebra K A] : A →+* A where
  toFun x := x^(p^r)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  map_add' x y := by
    nontriviality A
    letI : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap K A) p
      (Fact.out : p.Prime).ne_zero
    exact add_pow_expChar_pow x y p r

def power (r : ℕ) (A : Type u) [CommRing A] [Algebra K A] :
    SpecialLinearGroup I A →* SpecialLinearGroup I A :=
  SpecialLinearGroup.map (scalarPower K p r A)

theorem power_entry (r : ℕ) (A : Type u) [CommRing A] [Algebra K A]
    (g : SpecialLinearGroup I A) (i j : I) :
    (power K I p r A g).val i j=g.val i j^(p^r) := rfl

theorem power_natural (r : ℕ) (A B : Type u) [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.map f.toRingHom (power K I p r A g)=
      power K I p r B (SpecialLinearGroup.map f.toRingHom g) := by
  apply Subtype.ext
  ext i j
  exact map_pow f (g.val i j) (p^r)

theorem power_zero (A : Type u) [CommRing A] [Algebra K A]
    (g : SpecialLinearGroup I A) : power K I p 0 A g=g := by
  apply Subtype.ext
  ext i j
  change g.val i j^(p^0)=g.val i j
  rw [pow_zero,pow_one]

theorem power_add (r s : ℕ) (A : Type u) [CommRing A] [Algebra K A]
    (g : SpecialLinearGroup I A) :
    power K I p (r+s) A g=power K I p r A (power K I p s A g) := by
  apply Subtype.ext
  ext i j
  change g.val i j^(p^(r+s))=(g.val i j^(p^s))^(p^r)
  rw [←pow_mul,pow_add,Nat.mul_comm (p^r) (p^s)]

section Ring
variable (A B : Type u) [CommRing A] [CommRing B]

theorem graph_natural (f : A →+* B) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.map f (SpecialLinearCorrectedGraphR6.inverseTranspose I A g)=
      SpecialLinearCorrectedGraphR6.inverseTranspose I B (SpecialLinearGroup.map f g) := by
  apply Subtype.ext
  exact congrArg (fun x : SpecialLinearGroup I B => x.val.transpose)
    (map_inv (SpecialLinearGroup.map f) g)

theorem reindex_natural (f : A →+* B) (e : Equiv.Perm I) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.map f (SpecialLinearCorrectedGraphR6.reindex I A e g)=
      SpecialLinearCorrectedGraphR6.reindex I B e (SpecialLinearGroup.map f g) := by
  apply Subtype.ext
  rfl

theorem graph_square (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.inverseTranspose I A
      (SpecialLinearCorrectedGraphR6.inverseTranspose I A g)=g :=
  (SpecialLinearCorrectedGraphR6.inverseTranspose I A).left_inv g

theorem reindex_one (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.reindex I A (1 : Equiv.Perm I) g=g := by
  apply Subtype.ext
  rfl

theorem reindex_mul (e f : Equiv.Perm I) (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.reindex I A (e*f) g=
      SpecialLinearCorrectedGraphR6.reindex I A e
        (SpecialLinearCorrectedGraphR6.reindex I A f g) := by
  apply Subtype.ext
  rfl

theorem graph_reindex (e : Equiv.Perm I) (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.inverseTranspose I A
      (SpecialLinearCorrectedGraphR6.reindex I A e g)=
    SpecialLinearCorrectedGraphR6.reindex I A e
      (SpecialLinearCorrectedGraphR6.inverseTranspose I A g) := by
  apply Subtype.ext
  have hi := map_inv (SpecialLinearCorrectedGraphR6.reindex I A e) g
  exact congrArg (fun x : SpecialLinearGroup I A => x.val.transpose) hi.symm

end Ring

theorem graph_power (r : ℕ) (A : Type u) [CommRing A] [Algebra K A]
    (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.inverseTranspose I A (power K I p r A g)=
      power K I p r A (SpecialLinearCorrectedGraphR6.inverseTranspose I A g) :=
  (graph_natural I A A (scalarPower K p r A) g).symm

theorem reindex_power (r : ℕ) (A : Type u) [CommRing A] [Algebra K A]
    (e : Equiv.Perm I) (g : SpecialLinearGroup I A) :
    SpecialLinearCorrectedGraphR6.reindex I A e (power K I p r A g)=
      power K I p r A (SpecialLinearCorrectedGraphR6.reindex I A e g) :=
  (reindex_natural I A A (scalarPower K p r A) e g).symm

end Feit.SpecialLinearPolynomialActionsR8
