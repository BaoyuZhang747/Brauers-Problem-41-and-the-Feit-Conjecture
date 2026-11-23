import Feit.ConductorWidthWeilSimilitude

/-! A genuine symplectic lift of the original unitary graph involution.
The coefficient has norm minus one, so the lift squares to vector negation
and fixes the Heisenberg centre. No representation or outer trace is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthUnitaryHeisenberg
open QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def outerCoefficient : (QuadraticField q)ˣ := normLift q (-1)

theorem outerCoefficient_norm :
    frob q (outerCoefficient q : QuadraticField q) * outerCoefficient q = -1 := by
  simpa only [outerCoefficient, Units.val_neg, Units.val_one, map_neg, map_one] using
    normLift_property q (-1)

def frobeniusVector (v : Space q) : Space q := fun i => frob q (v i)

theorem hermitian_frobenius (v w : Space q) :
    hermitian q (frobeniusVector q v) (frobeniusVector q w) =
      frob q (hermitian q v w) := by
  simp only [hermitian, frobeniusVector, map_sum, map_mul, frob_frob]

theorem symplectic_frobenius (v w : Space q) :
    symplectic q (frobeniusVector q v) (frobeniusVector q w) = -symplectic q v w := by
  apply (castF q).injective
  rw [map_neg, symplectic_apply, symplectic_apply, hermitian_frobenius, cast_trace, cast_trace]
  simp only [map_mul, frob_anti, frob_frob]
  ring

def outerVector : Space q ≃ₗ[ZMod q] Space q where
  toFun v := (outerCoefficient q : QuadraticField q) • frobeniusVector q v
  invFun v := fun i => frob q (((outerCoefficient q)⁻¹ : (QuadraticField q)ˣ) * v i)
  left_inv v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, frobeniusVector, ← mul_assoc, Units.inv_mul,
      one_mul, frob_frob]
  right_inv v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, frobeniusVector, frob_frob, ← mul_assoc,
      Units.mul_inv, one_mul]
  map_add' v w := by
    funext i
    simp [frobeniusVector, mul_add, -sigma_apply]
  map_smul' c v := by
    funext i
    simp [frobeniusVector, Algebra.smul_def, -sigma_apply]
    ring

theorem outerVector_apply (v : Space q) :
    outerVector q v = (outerCoefficient q : QuadraticField q) • frobeniusVector q v := rfl

theorem symplectic_outerVector (v w : Space q) :
    symplectic q (outerVector q v) (outerVector q w) = symplectic q v w := by
  change symplectic q ((normLift q (-1) : QuadraticField q) • frobeniusVector q v)
    ((normLift q (-1) : QuadraticField q) • frobeniusVector q w) = _
  rw [symplectic_scaled, symplectic_frobenius]
  simp

theorem outerVector_square (v : Space q) : outerVector q (outerVector q v) = -v := by
  funext i
  change (outerCoefficient q : QuadraticField q) *
    frob q ((outerCoefficient q : QuadraticField q) * frob q (v i)) = -v i
  rw [map_mul, frob_frob, ← mul_assoc, mul_comm (outerCoefficient q : QuadraticField q),
    outerCoefficient_norm]
  simp

def outerAutomorphism : MulAut (Heisenberg q) where
  toFun a := ⟨outerVector q a.vector, a.scalar⟩
  invFun a := ⟨(outerVector q).symm a.vector, a.scalar⟩
  left_inv a := Heisenberg.ext ((outerVector q).symm_apply_apply a.vector) rfl
  right_inv a := Heisenberg.ext ((outerVector q).apply_symm_apply a.vector) rfl
  map_mul' a b := by
    apply Heisenberg.ext
    · exact (outerVector q).map_add _ _
    · change a.scalar + b.scalar + symplectic q a.vector b.vector / 2 =
        a.scalar + b.scalar + symplectic q (outerVector q a.vector) (outerVector q b.vector) / 2
      rw [symplectic_outerVector]

theorem outerAutomorphism_centre (z : Multiplicative (ZMod q)) :
    outerAutomorphism q (centre q z) = centre q z :=
  Heisenberg.ext ((outerVector q).map_zero) rfl

theorem outerAutomorphism_square : (outerAutomorphism q) ^ 2 = parity q := by
  apply MulEquiv.ext
  intro a
  apply Heisenberg.ext
  · exact outerVector_square q a.vector
  · rfl

theorem parity_square : (parity q) ^ 2 = 1 := by
  apply MulEquiv.ext
  intro a
  exact Heisenberg.ext (neg_neg a.vector) rfl

theorem parity_ne_one (hq : Admissible q) : parity q ≠ 1 := by
  intro he
  have h : (-1 : QuadraticField q) = 1 :=
    congrArg (fun f : MulAut (Heisenberg q) => (f (lift q (fun _ => 1))).vector 0) he
  apply two_ne_zero q hq
  linear_combination -h

theorem outerAutomorphism_four : (outerAutomorphism q) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, outerAutomorphism_square, parity_square]

theorem outerAutomorphism_order (hq : Admissible q) : orderOf (outerAutomorphism q) = 4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · simpa only [pow_one, outerAutomorphism_square] using parity_ne_one q hq
  · simpa only [Nat.reduceAdd, Nat.reducePow] using outerAutomorphism_four q

abbrev graphGeneral : MulAut (GU3 q) :=
  StandardGeneralUnitaryAutomorphismsR3.graph (ZMod q) (QuadraticField q) (quadratic_degree q) 3

theorem outerVector_unitary (g : GU3 q) (v : Space q) :
    outerVector q (unitaryVector q g v) =
      unitaryVector q (graphGeneral q g) (outerVector q v) := by
  funext i
  change (outerCoefficient q : QuadraticField q) * frob q (g.val.val.mulVec v i) =
    ((g.val.val.map (frob q)).mulVec
      (fun j => (outerCoefficient q : QuadraticField q) * frob q (v j))) i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem outerAutomorphism_unitary (g : GU3 q) (a : Heisenberg q) :
    outerAutomorphism q (unitaryAction q g a) =
      unitaryAction q (graphGeneral q g) (outerAutomorphism q a) :=
  Heisenberg.ext (outerVector_unitary q g a.vector) rfl

theorem graphGeneral_specialInclusion (g : SU3 q) :
    graphGeneral q (specialInclusion q g) = specialInclusion q (graphInvolution q g) := rfl

theorem outerAutomorphism_special (g : SU3 q) (a : Heisenberg q) :
    outerAutomorphism q (unitaryAction q (specialInclusion q g) a) =
      unitaryAction q (specialInclusion q (graphInvolution q g)) (outerAutomorphism q a) := by
  rw [outerAutomorphism_unitary, graphGeneral_specialInclusion]

theorem outerAutomorphism_conjugation (g : GU3 q) :
    outerAutomorphism q * unitaryAction q g * (outerAutomorphism q)⁻¹ =
      unitaryAction q (graphGeneral q g) := by
  apply MulEquiv.ext
  intro a
  change outerAutomorphism q (unitaryAction q g ((outerAutomorphism q).symm a)) = _
  rw [outerAutomorphism_unitary, MulEquiv.apply_symm_apply]

end Feit.ConductorWidthWeil
