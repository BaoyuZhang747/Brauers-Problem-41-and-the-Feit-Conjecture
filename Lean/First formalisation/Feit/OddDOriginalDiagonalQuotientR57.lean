import Feit.CentralQuotientFixedObstruction
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod

/-! The original tau=0 diagonal quotient in the retained ODR1--5 model.
H is the SAME Spin point group and T the SAME external rank-two torus.
The kernel is literally z |-> (z,j(z)^-1). The four central normal forms
and the actual Frobenius equations on z0/omega are original geometric
inputs. In particular tau=e+c*r, not the untwisted graph exponent.
No exponent-two law for omega is assumed: odd rank can have centre C4.
The actual positive Lang laws on these two connected factors give onto;
the retained obstruction theorem and fixed product factorization give
the exact N sup T kernel. No quotient order, onto or kernel outcome is
an input. Identifying this point model with the original ambient G and
its centralizer coordinates remains an explicit application obligation. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalDiagonalQuotientR57
open CentralQuotientFixedObstruction

variable {H T : Type*} [Group H] [CommGroup T]

def antidiagonal (j : Subgroup.center H →* T) : Subgroup.center H →* H × T :=
  (Subgroup.center H).subtype.prod (invMonoidHom.comp j)

def diagonalKernel (j : Subgroup.center H →* T) : Subgroup (H × T) :=
  (antidiagonal j).range

private theorem diagonal_central (j : Subgroup.center H →* T) :
    diagonalKernel j ≤ Subgroup.center (H × T) := by
  rintro _ ⟨c, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Prod.ext
  · exact Subgroup.mem_center_iff.mp c.property g.1
  · exact mul_comm _ _

instance diagonal_normal (j : Subgroup.center H →* T) : (diagonalKernel j).Normal := by
  constructor
  intro a ha b
  have hc := Subgroup.mem_center_iff.mp (diagonal_central j ha) b
  simpa only [hc, mul_assoc, mul_inv_cancel, mul_one] using ha

def centreWord (z omega : Subgroup.center H) (v : Bool × Bool) : Subgroup.center H :=
  (if v.1 then z else 1) * (if v.2 then omega else 1)

/-- Four actual centre words are distinct, including when omega has order four. -/
theorem centre_card_four (z omega : Subgroup.center H)
    (hz : z ≠ 1) (hzz : z * z = 1) (hw : omega ≠ 1) (hwz : omega ≠ z)
    (hwords : Function.Surjective (centreWord z omega)) :
    Nat.card (Subgroup.center H) = 4 := by
  have hzw1 : z * omega ≠ 1 := by
    intro h
    exact hwz (mul_left_cancel (h.trans hzz.symm))
  have hzwz : z * omega ≠ z := by
    intro h
    exact hw (mul_left_cancel (h.trans (mul_one z).symm))
  have hzww : z * omega ≠ omega := by
    intro h
    exact hz (mul_right_cancel (h.trans (one_mul omega).symm))
  have hinj : Function.Injective (centreWord z omega) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    cases a <;> cases b <;> cases c <;> cases d <;>
      dsimp only [centreWord] at he <;>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at he <;>
      first
      | rfl
      | exact (hz he).elim
      | exact (hz he.symm).elim
      | exact (hw he).elim
      | exact (hw he.symm).elim
      | exact (hwz he).elim
      | exact (hwz he.symm).elim
      | exact (hzw1 he).elim
      | exact (hzw1 he.symm).elim
      | exact (hzwz he).elim
      | exact (hzwz he.symm).elim
      | exact (hzww he).elim
      | exact (hzww he.symm).elim
  calc
    Nat.card (Subgroup.center H) = Nat.card (Bool × Bool) :=
      Nat.card_congr (Equiv.ofBijective (centreWord z omega) ⟨hinj,hwords⟩).symm
    _ = 4 := by simp [Nat.card_eq_fintype_card]

/-- The literal generator equations, not a cardinality assertion, fix the kernel. -/
theorem diagonal_fixed (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (z omega : Subgroup.center H)
    (hwords : Function.Surjective (centreWord z omega))
    (hHz : FH (z : H) = z) (hHw : FH (omega : H) = omega)
    (hTz : FT (j z) = j z) (hTw : FT (j omega) = j omega) :
    ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := hwords c
  cases a <;> cases b <;>
    apply Prod.ext <;>
    simp [antidiagonal, centreWord, hHz, hHw, hTz, hTw]

private def leftFixed (FH : H →* H) (FT : T →* T) :
    sourceFixed FH →* sourceFixed (FH.prodMap FT) where
  toFun h := ⟨((h : H),1), by exact Prod.ext h.property (map_one FT)⟩
  map_one' := rfl
  map_mul' h k := by apply Subtype.ext; exact Prod.ext rfl (one_mul 1).symm

private def rightFixed (FH : H →* H) (FT : T →* T) :
    sourceFixed FT →* sourceFixed (FH.prodMap FT) where
  toFun t := ⟨(1,(t : T)), by exact Prod.ext (map_one FH) t.property⟩
  map_one' := rfl
  map_mul' t u := by apply Subtype.ext; exact Prod.ext (one_mul 1).symm rfl

private theorem fixed_projection_range (j : Subgroup.center H →* T)
    (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x) :
    (fixedProjection (diagonalKernel j) (FH.prodMap FT) hf).range =
      ((fixedProjection (diagonalKernel j) (FH.prodMap FT) hf).comp (leftFixed FH FT)).range ⊔
      ((fixedProjection (diagonalKernel j) (FH.prodMap FT) hf).comp (rightFixed FH FT)).range := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    let a : sourceFixed FH := ⟨g.val.1, congrArg Prod.fst g.property⟩
    let b : sourceFixed FT := ⟨g.val.2, congrArg Prod.snd g.property⟩
    have hg : g = leftFixed FH FT a * rightFixed FH FT b := by
      apply Subtype.ext
      exact Prod.ext (mul_one _).symm (one_mul _).symm
    rw [hg, map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨a,rfl⟩)
      (Subgroup.mem_sup_right ⟨b,rfl⟩)
  · apply sup_le
    · rintro _ ⟨a,rfl⟩
      exact ⟨leftFixed FH FT a,rfl⟩
    · rintro _ ⟨b,rfl⟩
      exact ⟨rightFixed FH FT b,rfl⟩

/-- The exact rational Spin and central-torus images in the original quotient. -/
def spinImage (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x) :
    Subgroup (targetFixed (diagonalKernel j) (FH.prodMap FT) hf) :=
  ((fixedProjection (diagonalKernel j) (FH.prodMap FT) hf).comp (leftFixed FH FT)).range

def torusImage (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x) :
    Subgroup (targetFixed (diagonalKernel j) (FH.prodMap FT) hf) :=
  ((fixedProjection (diagonalKernel j) (FH.prodMap FT) hf).comp (rightFixed FH FT)).range

/-- The SAME actual obstruction, with a public name for subsequent original callers. -/
def boundary (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (hf : ∀ x ∈ diagonalKernel j, (FH.prodMap FT) x = x) :
    targetFixed (diagonalKernel j) (FH.prodMap FT) hf →* diagonalKernel j :=
  obstruction (diagonalKernel j) (FH.prodMap FT) hf (diagonal_central j)

/-- The actual obstruction has precisely the original kernel, is onto, and
has order-four target. The two Lang inputs concern the same connected factors. -/
theorem original_diagonal_data (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (z omega : Subgroup.center H)
    (hz : z ≠ 1) (hzz : z * z = 1) (hw : omega ≠ 1) (hwz : omega ≠ z)
    (hwords : Function.Surjective (centreWord z omega))
    (hHz : FH (z : H) = z) (hHw : FH (omega : H) = omega)
    (hTz : FT (j z) = j z) (hTw : FT (j omega) = j omega)
    (hLangH : ∀ h : H, ∃ a : H, FH a * a⁻¹ = h)
    (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t) :
    let hf := diagonal_fixed j FH FT z omega hwords hHz hHw hTz hTw
    let q := boundary j FH FT hf
    Function.Surjective q ∧
      q.ker = spinImage j FH FT hf ⊔ torusImage j FH FT hf ∧
      Nat.card (diagonalKernel j) = 4 := by
  let hf := diagonal_fixed j FH FT z omega hwords hHz hHw hTz hTw
  let q := boundary j FH FT hf
  change Function.Surjective q ∧ q.ker = spinImage j FH FT hf ⊔ torusImage j FH FT hf ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro c
    obtain ⟨a,ha⟩ := hLangH c.val.1
    obtain ⟨b,hb⟩ := hLangT c.val.2
    have hd : (FH.prodMap FT) (a,b) * (a,b)⁻¹ = c.val := Prod.ext ha hb
    have hfixed : quotientEndomorphism (diagonalKernel j) (FH.prodMap FT) hf
        (QuotientGroup.mk' (diagonalKernel j) (a,b)) =
          QuotientGroup.mk' (diagonalKernel j) (a,b) := by
      change QuotientGroup.mk' (diagonalKernel j) ((FH.prodMap FT) (a,b)) =
        QuotientGroup.mk' (diagonalKernel j) (a,b)
      apply QuotientGroup.eq_iff_div_mem.mpr
      simpa only [div_eq_mul_inv, hd] using c.property
    let t : targetFixed (diagonalKernel j) (FH.prodMap FT) hf :=
      ⟨QuotientGroup.mk' (diagonalKernel j) (a,b), hfixed⟩
    refine ⟨t, Subtype.ext ?_⟩
    exact (obstruction_eq_difference (diagonalKernel j) (FH.prodMap FT) hf
      (diagonal_central j) t (a,b) rfl).trans hd
  · exact (obstruction_kernel (diagonalKernel j) (FH.prodMap FT) hf
      (diagonal_central j)).trans (fixed_projection_range j FH FT hf)
  · have hi : Function.Injective (antidiagonal j) := by
      intro c d he
      apply Subtype.ext
      exact congrArg Prod.fst he
    calc
      Nat.card (diagonalKernel j) = Nat.card (Subgroup.center H) :=
        Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv
      _ = 4 := centre_card_four z omega hz hzz hw hwz hwords

end Feit.OddDOriginalDiagonalQuotientR57
