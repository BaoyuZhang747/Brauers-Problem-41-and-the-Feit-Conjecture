import Feit.HeckeCoxeterBasisInputR2
import Mathlib.GroupTheory.Coxeter.Length

/-! Actual coefficient change on the presented Hecke algebra. The quadratic
and braid relations construct the map. Reduced words then force compatibility
with any two genuine reduced-word bases; this compatibility is not an input.
The final type-A theorem uses exactly the existing universal basis input. -/

noncomputable section
universe u
namespace Feit.HeckeCoefficientChangeR13
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2

variable {R S ι : Type*} [CommRing R] [CommRing S]

def changeCoefficients (φ : R →+* S) (M : CoxeterMatrix ι) (q : ι → R) :
    CoxeterHeckePresentationR2.Algebra R M q →+*
      CoxeterHeckePresentationR2.Algebra S M (φ ∘ q) := by
  letI : _root_.Algebra R (CoxeterHeckePresentationR2.Algebra S M (φ ∘ q)) :=
    _root_.Algebra.compHom _ φ
  exact (evaluate R M q (generator S M (φ ∘ q))
    (fun i => quadratic S M (φ ∘ q) i)
    (fun i j => braid S M (φ ∘ q) i j)).toRingHom

theorem change_generator (φ : R →+* S) (M : CoxeterMatrix ι) (q : ι → R) (i : ι) :
    changeCoefficients φ M q (generator R M q i) = generator S M (φ ∘ q) i := by
  letI : _root_.Algebra R (CoxeterHeckePresentationR2.Algebra S M (φ ∘ q)) :=
    _root_.Algebra.compHom _ φ
  exact evaluate_generator R M q (generator S M (φ ∘ q))
    (fun j => quadratic S M (φ ∘ q) j)
    (fun j k => braid S M (φ ∘ q) j k) i

theorem change_scalar (φ : R →+* S) (M : CoxeterMatrix ι) (q : ι → R) (r : R) :
    changeCoefficients φ M q (algebraMap R _ r) = algebraMap S _ (φ r) := by
  letI : _root_.Algebra R (CoxeterHeckePresentationR2.Algebra S M (φ ∘ q)) :=
    _root_.Algebra.compHom _ φ
  exact (evaluate R M q (generator S M (φ ∘ q))
    (fun i => quadratic S M (φ ∘ q) i)
    (fun i j => braid S M (φ ∘ q) i j)).commutes r

theorem change_smul (φ : R →+* S) (M : CoxeterMatrix ι) (q : ι → R)
    (r : R) (x : CoxeterHeckePresentationR2.Algebra R M q) :
    changeCoefficients φ M q (r • x) = φ r • changeCoefficients φ M q x := by
  simp only [_root_.Algebra.smul_def, map_mul, change_scalar]

theorem change_word (φ : R →+* S) (M : CoxeterMatrix ι) (q : ι → R) (ω : List ι) :
    changeCoefficients φ M q (word (generator R M q) ω) =
      word (generator S M (φ ∘ q)) ω := by
  induction ω with
  | nil => simp only [word_nil, map_one]
  | cons i ω ih => rw [word_cons, map_mul, change_generator, ih, word_cons]

theorem change_basis (φ : R →+* S) (M : CoxeterMatrix ι) (q : ι → R)
    (B : ReducedWordBasis R M q) (C : ReducedWordBasis S M (φ ∘ q)) (w : M.Group) :
    changeCoefficients φ M q (B.basis w) = C.basis w := by
  obtain ⟨ω, hω, hw⟩ := M.toCoxeterSystem.exists_isReduced w
  rw [hw, B.reduced_word ω hω, C.reduced_word ω hω, change_word]

theorem change_repr (φ : R →+* S) (M : CoxeterMatrix ι) (q : ι → R)
    [Finite M.Group] (B : ReducedWordBasis R M q) (C : ReducedWordBasis S M (φ ∘ q))
    (x : CoxeterHeckePresentationR2.Algebra R M q) (w : M.Group) :
    C.basis.repr (changeCoefficients φ M q x) w = φ (B.basis.repr x w) := by
  classical
  letI : Fintype M.Group := Fintype.ofFinite _
  have he : changeCoefficients φ M q x =
      ∑ v, φ (B.basis.repr x v) • C.basis v := by
    conv_lhs => rw [← B.basis.sum_repr x]
    simp only [map_sum, change_smul, change_basis φ M q B C]
  rw [he]
  exact congrFun (C.basis.repr_sum_self (fun v => φ (B.basis.repr x v))) w

theorem typeA_change_repr (hBasis : TypeABasisInput.{u})
    (R S : Type u) [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (hn : 1 ≤ n) (q : R) (hq : IsUnit q)
    (x : TypeA R n q) (w : (CoxeterMatrix.A (n - 1)).Group) :
    (typeABasis hBasis S n hn (φ q) (hq.map φ)).basis.repr
        (changeCoefficients φ (CoxeterMatrix.A (n - 1)) (fun _ => q) x) w =
      φ ((typeABasis hBasis R n hn q hq).basis.repr x w) := by
  letI : Finite (CoxeterMatrix.A (n - 1)).Group := typeA_finite hBasis R n hn q hq
  exact change_repr φ (CoxeterMatrix.A (n - 1)) (fun _ => q)
    (typeABasis hBasis R n hn q hq) (typeABasis hBasis S n hn (φ q) (hq.map φ)) x w

end Feit.HeckeCoefficientChangeR13
