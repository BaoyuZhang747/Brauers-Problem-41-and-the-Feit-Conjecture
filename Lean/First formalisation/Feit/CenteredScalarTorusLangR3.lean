import Feit.AlgClosedScalarLangR3
import Feit.CenteredInvertibleCentralizerR3

/-! Root-based Lang solutions inside the actual centered block-scalar matrix
torus. The coordinate equivalence is constructed from the injective matrix
embedding. Actual Frobenius and inverse-Frobenius automorphisms are transported
through that equivalence. Identification with a datum's stabilizer and its
compatible ambient automorphism is a separate geometric obligation. -/

noncomputable section
namespace Feit.CenteredScalarTorusLangR3
open CenteredInvertibleCentralizerR3 CenteredBlockScalarCentralizerR3
open AlgClosedScalarLangR3

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (hp : ∀ s, 0 < lengths s)

abbrev torus := (scalarUnitHom (K := K) lengths).range

/-- The actual block-scalar matrix torus, with all coordinates retained. -/
def coordinates : (S → Kˣ) ≃* torus K lengths :=
  MulEquiv.ofBijective (scalarUnitHom (K := K) lengths).rangeRestrict
    ⟨fun _ _ h => scalarUnitHom_injective lengths hp (congrArg Subtype.val h),
      (scalarUnitHom (K := K) lengths).rangeRestrict_surjective⟩

@[simp] theorem coordinates_matrix (c : S → Kˣ) :
    (coordinates K lengths hp c).val.val = blockScalar lengths (fun s => (c s : K)) := rfl

include hp in
theorem linearLang_surjective [IsAlgClosed K] (q : ℕ) (hq : 2 ≤ q) :
    Function.Surjective (fun x : torus K lengths => x⁻¹ * x ^ q) := by
  intro u
  obtain ⟨c, hc⟩ := AlgClosedScalarLangR3.linearTupleLang_surjective K S q hq
    ((coordinates K lengths hp).symm u)
  refine ⟨coordinates K lengths hp c, ?_⟩
  dsimp only at hc ⊢
  rw [← map_inv, ← map_pow, ← map_mul, hc, MulEquiv.apply_symm_apply]

include hp in
theorem unitaryLang_surjective [IsAlgClosed K] (q : ℕ) :
    Function.Surjective (fun x : torus K lengths => x⁻¹ * (x ^ q)⁻¹) := by
  intro u
  obtain ⟨c, hc⟩ := AlgClosedScalarLangR3.unitaryTupleLang_surjective K S q
    ((coordinates K lengths hp).symm u)
  refine ⟨coordinates K lengths hp c, ?_⟩
  dsimp only at hc ⊢
  rw [← map_inv, ← map_pow, ← map_inv, ← map_mul, hc, MulEquiv.apply_symm_apply]

section Frobenius
variable [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

def tupleFrobenius (f : ℕ) : (S → Kˣ) ≃* (S → Kˣ) :=
  MulEquiv.piCongrRight (fun _ : S => unitFrobenius K p f)

def inverseTupleFrobenius (f : ℕ) : (S → Kˣ) ≃* (S → Kˣ) :=
  MulEquiv.piCongrRight (fun _ : S => inverseUnitFrobenius K p f)

def frobenius (f : ℕ) : torus K lengths ≃* torus K lengths :=
  (coordinates K lengths hp).symm.trans
    ((tupleFrobenius (S := S) K p f).trans (coordinates K lengths hp))

def inverseFrobenius (f : ℕ) : torus K lengths ≃* torus K lengths :=
  (coordinates K lengths hp).symm.trans
    ((inverseTupleFrobenius (S := S) K p f).trans (coordinates K lengths hp))

@[simp] theorem frobenius_coordinates (f : ℕ) (c : S → Kˣ) :
    frobenius K lengths hp p f (coordinates K lengths hp c) =
      coordinates K lengths hp (tupleFrobenius K p f c) := by
  simp only [frobenius, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

@[simp] theorem inverseFrobenius_coordinates (f : ℕ) (c : S → Kˣ) :
    inverseFrobenius K lengths hp p f (coordinates K lengths hp c) =
      coordinates K lengths hp (inverseTupleFrobenius K p f c) := by
  simp only [inverseFrobenius, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

@[simp] theorem frobenius_apply (f : ℕ) (u : torus K lengths) :
    frobenius K lengths hp p f u = u ^ (p ^ f) := by
  obtain ⟨c, rfl⟩ := (coordinates K lengths hp).surjective u
  rw [frobenius_coordinates, ← map_pow]
  apply congrArg
  funext s
  exact unitFrobenius_apply K p f (c s)

@[simp] theorem inverseFrobenius_apply (f : ℕ) (u : torus K lengths) :
    inverseFrobenius K lengths hp p f u = (u ^ (p ^ f))⁻¹ := by
  obtain ⟨c, rfl⟩ := (coordinates K lengths hp).surjective u
  rw [inverseFrobenius_coordinates, ← map_pow, ← map_inv]
  apply congrArg
  funext s
  exact inverseUnitFrobenius_apply K p f (c s)

theorem frobenius_lang_surjective (f : ℕ) (hf : 0 < f) :
    Function.Surjective (fun x : torus K lengths => x⁻¹ * frobenius K lengths hp p f x) := by
  simp only [frobenius_apply]
  apply linearLang_surjective K lengths hp
  exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hf.ne' p)

theorem inverseFrobenius_lang_surjective (f : ℕ) :
    Function.Surjective
      (fun x : torus K lengths => x⁻¹ * inverseFrobenius K lengths hp p f x) := by
  simp only [inverseFrobenius_apply]
  exact unitaryLang_surjective K lengths hp (p ^ f)

end Frobenius
end Feit.CenteredScalarTorusLangR3
