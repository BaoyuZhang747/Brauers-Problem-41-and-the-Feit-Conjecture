import Feit.F4MiddleLeviRationalGeneratorR30
import Feit.F4MiddleLeviRationalTransportR31
import Feit.HeckeIntertwinerScalarDescentR18

/-! The SAME two original normalized operators give the full rational B2
commutant. Quadratic and braid relations are reflected through the actual
coinduced comparison, and the existing faithful descent theorem supplies
fullness. The complex HC realization remains an independent source fact.
No rational square root or rational finite-order extension is assumed. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.F4MiddleLeviRationalFullR31
open Representation ParabolicLeviProjectionR13 CoxeterHeckePresentationR2

variable {G : Type*} [Group G] [Fintype G]
  (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] {d : ℕ}
  (rhoQ : Representation ℚ L (Fin d → ℚ))
  (rho : Representation ℂ L (Fin d → ℂ))
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
  (Q : ℚ)

local notation "RQ" => coind P.subtype (inflate P L U hLP hUP hdis hfactor rhoQ)
local notation "RC" => coind P.subtype (inflate P L U hLP hUP hdis hfactor rho)
local notation "EQ" => CarterCoefficientCommutantBaseChangeR18.comparison
  P L U hLP hUP hdis hfactor rhoQ rho e
local notation "H" => CoxeterHeckePresentationR2.Algebra ℚ (CoxeterMatrix.B 2) (fun _ => Q)

/-- Fullness and all-element compatibility are deductions from the same
two rational generator images and the genuine complex HC realization. -/
theorem exists_full_equiv
    (Phi : ℂ ⊗[ℚ] H ≃ₐ[ℂ] IntertwiningMap RC RC)
    (B : Fin 2 → IntertwiningMap RQ RQ)
    (hB : ∀ i, EQ (1 ⊗ₜ[ℚ] B i) =
      Phi (1 ⊗ₜ[ℚ] generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i)) :
    ∃ PhiQ : H ≃ₐ[ℚ] IntertwiningMap RQ RQ,
      (∀ i, PhiQ (generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i) = B i) ∧
      ∀ x, EQ (1 ⊗ₜ[ℚ] PhiQ x) = Phi (1 ⊗ₜ[ℚ] x) := by
  letI : _root_.Algebra ℚ (IntertwiningMap RC RC) :=
    _root_.Algebra.restrictScalars ℚ ℂ (IntertwiningMap RC RC)
  letI : IsScalarTower ℚ ℂ (IntertwiningMap RC RC) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jQ : IntertwiningMap RQ RQ →ₐ[ℚ] IntertwiningMap RC RC :=
    ((EQ).toAlgHom.restrictScalars ℚ).comp _root_.Algebra.TensorProduct.includeRight
  let jH : H →ₐ[ℚ] IntertwiningMap RC RC :=
    (Phi.toAlgHom.restrictScalars ℚ).comp _root_.Algebra.TensorProduct.includeRight
  have hj (i : Fin 2) : jQ (B i) =
      jH (generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i) := hB i
  have hquadI (i : Fin 2) :
      (B i - algebraMap ℚ (IntertwiningMap RQ RQ) Q) * (B i + 1) = 0 := by
    apply F4MiddleLeviRationalTransportR31.comparison_reflects
      P L U hLP hUP hdis hfactor rhoQ rho e
    change jQ ((B i - algebraMap ℚ _ Q) * (B i + 1)) = jQ 0
    have hsub (x y : IntertwiningMap RQ RQ) :
        jQ (x - y) = jQ x - jQ y := by
      have hs : (x - y) + y = x := by
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        funext g k
        change ((x v).val g k - (y v).val g k) + (y v).val g k = (x v).val g k
        exact sub_add_cancel _ _
      have hc : jQ (x - y) + jQ y = jQ x := by
        calc
          jQ (x - y) + jQ y = jQ ((x - y) + y) := (jQ.map_add _ _).symm
          _ = jQ x := congrArg jQ hs
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      funext g k
      have hcv := congrArg (fun T : IntertwiningMap RC RC => (T v).val g k) hc
      change (jQ (x - y) v).val g k + (jQ y v).val g k = (jQ x v).val g k at hcv
      change (jQ (x - y) v).val g k = (jQ x v).val g k - (jQ y v).val g k
      exact eq_sub_iff_add_eq.mpr hcv
    simpa only [map_mul, hsub, map_sub, map_add, map_one, map_zero, AlgHom.commutes, hj] using
      congrArg jH (quadratic ℚ (CoxeterMatrix.B 2) (fun _ => Q) i)
  have hbraidI (i j : Fin 2) :
      word B (CoxeterSystem.braidWord (CoxeterMatrix.B 2) i j) =
        word B (CoxeterSystem.braidWord (CoxeterMatrix.B 2) j i) := by
    apply F4MiddleLeviRationalTransportR31.comparison_reflects
      P L U hLP hUP hdis hfactor rhoQ rho e
    change jQ (word B _) = jQ (word B _)
    simpa only [word, map_list_prod, List.map_map, Function.comp_def, hj] using
      congrArg jH (braid ℚ (CoxeterMatrix.B 2) (fun _ => Q) i j)
  have hquad (i : Fin 2) :
      ((B i).toLinearMap - algebraMap ℚ (Module.End ℚ _) Q) *
        ((B i).toLinearMap + 1) = 0 :=
    congrArg (fun T : IntertwiningMap RQ RQ => T.toLinearMap) (hquadI i)
  let forget : IntertwiningMap RQ RQ →* Module.End ℚ _ :=
    { toFun := fun T => T.toLinearMap, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hbraid (i j : Fin 2) :
      word (fun a => (B a).toLinearMap) (CoxeterSystem.braidWord (CoxeterMatrix.B 2) i j) =
        word (fun a => (B a).toLinearMap) (CoxeterSystem.braidWord (CoxeterMatrix.B 2) j i) := by
    simpa only [word, map_list_prod, List.map_map, Function.comp_def,
      forget, MonoidHom.coe_mk, OneHom.coe_mk] using!
      congrArg forget (hbraidI i j)
  let PhiC := (HeckeScalarExtensionR18.scalarExtension ℚ ℂ
    (CoxeterMatrix.B 2) (fun _ => Q)).symm.trans Phi
  have hgen (i : Fin 2) : EQ (1 ⊗ₜ[ℚ] B i) =
      PhiC (generator ℂ (CoxeterMatrix.B 2) (fun _ => algebraMap ℚ ℂ Q) i) := by
    simpa only [PhiC, AlgEquiv.trans_apply,
      HeckeScalarExtensionR18.scalarExtension_symm_generator] using hB i
  let PhiQ := HeckeIntertwinerScalarDescentR18.descendedEquiv ℚ
    (CoxeterMatrix.B 2) (fun _ => Q) RQ B hquad hbraid ℂ EQ PhiC hgen
  refine ⟨PhiQ, ?_, ?_⟩
  · intro i
    exact HeckeIntertwinerScalarDescentR18.descendedEquiv_generator ℚ
      (CoxeterMatrix.B 2) (fun _ => Q) RQ B hquad hbraid ℂ EQ PhiC hgen i
  · intro x
    have hs := HeckeIntertwinerScalarDescentR18.one_tmul_square ℚ
      (CoxeterMatrix.B 2) (fun _ => Q) RQ B hquad hbraid ℂ EQ PhiC hgen x
    change EQ (1 ⊗ₜ[ℚ] PhiQ x) =
      Phi ((HeckeScalarExtensionR18.scalarExtension ℚ ℂ
        (CoxeterMatrix.B 2) (fun _ => Q)).symm
          (HeckeScalarExtensionR18.coefficientMap ℚ ℂ
            (CoxeterMatrix.B 2) (fun _ => Q) x)) at hs
    refine hs.trans (congrArg Phi ?_)
    apply (HeckeScalarExtensionR18.scalarExtension ℚ ℂ
      (CoxeterMatrix.B 2) (fun _ => Q)).injective
    simp only [AlgEquiv.apply_symm_apply,
      HeckeScalarExtensionR18.scalarExtension_tmul, one_smul]

variable [hirr : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ)]
  (n : Fin 2 → G) (hn : ∀ i, n i ∈ Subgroup.normalizer (L : Set G))
  (hout : ∀ i, n i ∉ P)
  (hinter : ∀ i, U.map (MulAut.conj (n i)⁻¹).toMonoidHom ⊓ P ≤ U)
  (hchar : ∀ i (l : L), rho.character (CarterCoefficientIntertwinerR15.inverseLeviAction L (n i) (hn i) l) =
    rho.character l)

include hirr hout hinter hchar in
/-- The original supported operators themselves supply the rational
generators; no rational Hecke action or braid relation is an input. -/
theorem exists_original_full_equiv
    (Phi : ℂ ⊗[ℚ] H ≃ₐ[ℂ] IntertwiningMap RC RC)
    (A : Fin 2 → IntertwiningMap RC RC)
    (hPhi : ∀ i, Phi (1 ⊗ₜ[ℚ] generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i) = A i)
    (hA : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace P
      (inflate P L U hLP hUP hdis hfactor rho) (n i))
    (hne : ∀ i, A i ≠ 0) (hQ : 1 < Q)
    (hquad : ∀ i, (A i).toLinearMap ^ 2 =
      ((Q : ℂ) - 1) • (A i).toLinearMap + (Q : ℂ) • 1) :
    ∃ PhiQ : H ≃ₐ[ℚ] IntertwiningMap RQ RQ,
      ∀ x, EQ (1 ⊗ₜ[ℚ] PhiQ x) = Phi (1 ⊗ₜ[ℚ] x) := by
  have hb (i : Fin 2) : ∃ B : IntertwiningMap RQ RQ, EQ (1 ⊗ₜ[ℚ] B) = A i := by
    obtain ⟨B, _, _, hB, _⟩ :=
      F4MiddleLeviRationalGeneratorR30.exists_same_rational_generator
        P L U hLP hUP hdis hfactor rhoQ rho e (n i) (hn i)
          (hout i) (hinter i) (hchar i) (A i) (hA i) (hne i) Q hQ (hquad i)
    exact ⟨B, hB⟩
  choose B hB using hb
  obtain ⟨PhiQ, _, hall⟩ := exists_full_equiv P L U hLP hUP hdis hfactor rhoQ rho e Q
    Phi B (fun i => (hB i).trans (hPhi i).symm)
  exact ⟨PhiQ, hall⟩

end Feit.F4MiddleLeviRationalFullR31
