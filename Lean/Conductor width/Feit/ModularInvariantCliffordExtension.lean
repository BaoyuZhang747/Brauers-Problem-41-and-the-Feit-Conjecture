import Feit.ModularInvariantProjectiveFactor
import Feit.CliffordHom

/-! An invariant finite-dimensional simple normal module over an algebraically
closed field has a genuine Clifford projective extension. Invariance is an
actual family of module equivalences. The quotient scalar factor, normalization
and cocycle law are derived, including in modular characteristic. -/

noncomputable section
namespace Feit.ModularInvariantProjective
open ModularCyclicExtension

variable {K A V : Type*} [Field K] [IsAlgClosed K] [Group A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
variable (N : Subgroup A) [N.Normal]
  (ρ : Representation K N V) [Representation.IsIrreducible ρ]
variable (hinv : ∀ a : A, Nonempty (Representation.Equiv ρ
  (ρ.comp (conjugationAction N a).toMonoidHom)))

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem scalarUnit_injective : Function.Injective (scalarUnit (K := K) (V := V)) := by
  intro c d h
  apply Units.ext
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective K hv
  simpa only [scalarUnit_coe, LinearMap.smul_apply, Module.End.one_apply] using
    congrArg (fun t : (Module.End K V)ˣ => (t : Module.End K V) v) h

@[simp] theorem factor_one_left (q : A ⧸ N) : factor N ρ hinv 1 q = 1 := by
  apply scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N ρ hinv (representative N q))
  simpa using (factor_representatives N ρ hinv 1 q).symm

@[simp] theorem factor_one_right (q : A ⧸ N) : factor N ρ hinv q 1 = 1 := by
  apply scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N ρ hinv (representative N q))
  simpa using (factor_representatives N ρ hinv q 1).symm

theorem factor_cocycle_elements (a b c : A) :
    factor N ρ hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) *
      factor N ρ hinv (QuotientGroup.mk' N a * QuotientGroup.mk' N b) (QuotientGroup.mk' N c) =
    factor N ρ hinv (QuotientGroup.mk' N b) (QuotientGroup.mk' N c) *
      factor N ρ hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b * QuotientGroup.mk' N c) := by
  apply scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N ρ hinv (a * b * c))
  simp only [map_mul]
  calc
    _ = (projective N ρ hinv a * projective N ρ hinv b) * projective N ρ hinv c := by
      rw [mul_assoc, ← map_mul (QuotientGroup.mk' N), ← projective_mul N ρ hinv (a * b) c]
      rw [← mul_assoc, ← projective_mul N ρ hinv a b]
    _ = projective N ρ hinv a * (projective N ρ hinv b * projective N ρ hinv c) := mul_assoc _ _ _
    _ = _ := by
      rw [projective_mul N ρ hinv b c]
      rw [← mul_assoc, ← (scalarUnit_commute
        (factor N ρ hinv (QuotientGroup.mk' N b) (QuotientGroup.mk' N c))
        (projective N ρ hinv a)).eq, mul_assoc]
      rw [projective_mul N ρ hinv a (b * c), map_mul, ← mul_assoc, mul_assoc a b c]

theorem factor_cocycle (q r s : A ⧸ N) :
    factor N ρ hinv q r * factor N ρ hinv (q * r) s =
      factor N ρ hinv r s * factor N ρ hinv q (r * s) := by
  simpa only [representative_quotient] using factor_cocycle_elements N ρ hinv
    (representative N q) (representative N r) (representative N s)

/-- The exact projective action on the original vector space. -/
def extension : CliffordHom.Extension N ρ where
  projective a := LinearMap.GeneralLinearGroup.toLinearEquiv (projective N ρ hinv a)
  factor := factor N ρ hinv
  normalized := ⟨factor_one_left N ρ hinv, factor_one_right N ρ hinv⟩
  mul a b x := by
    change (projective N ρ hinv a : Module.End K V)
      ((projective N ρ hinv b : Module.End K V) x) =
        (factor N ρ hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) : K) •
          (projective N ρ hinv (a * b) : Module.End K V) x
    have h := congrArg Units.val (projective_mul N ρ hinv a b)
    have hx := LinearMap.congr_fun h x
    simpa only [Units.val_mul, scalarUnit_coe, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply] using hx
  normal n x := by
    change (projective N ρ hinv (n : A) : Module.End K V) x = ρ n x
    rw [projective_normal]
    rfl

@[simp] theorem extension_factor (q r : A ⧸ N) :
    (extension N ρ hinv).factor q r = factor N ρ hinv q r := rfl

@[simp] theorem extension_projective (a : A) (x : V) :
    (extension N ρ hinv).projective a x = (projective N ρ hinv a : Module.End K V) x := rfl

omit [Nontrivial V] in
/-- Irreducibility supplies nontriviality; no extra hypothesis on the normal
module, characteristic, quotient order, or ambient group is needed. -/
def cliffordExtension : CliffordHom.Extension N ρ := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K N) ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  exact extension N ρ hinv

end Feit.ModularInvariantProjective
