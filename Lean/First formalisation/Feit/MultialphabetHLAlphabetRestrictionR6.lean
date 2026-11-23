import Feit.MultialphabetIndexRestrictionR6
import Feit.HallLittlewoodDegreeZeroR6

/-! Deleting scalar alphabets whose weights exceed the total degree preserves
actual normalized HL coefficients. The map is literal polynomial evaluation
at zero outside the injected alphabet, with no coordinate oracle. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetHLAlphabetRestrictionR6
open MvPolynomial MultialphabetHallLittlewoodBasisR3 MultialphabetSymmetricCoordinatesR3
open MultialphabetNormalizedBaseChangeR3 MultialphabetIndexRestrictionR6

variable {O B R : Type*} [Fintype O] [Fintype B] [DecidableEq O] [DecidableEq B]
  [CommRing R] (j : B → O) (hj : Function.Injective j) (n : ℕ)

def restrict (R : Type*) [CommRing R] (j : B → O) (n : ℕ) :
    MvPolynomial (O × Fin n) R →+* MvPolynomial (B × Fin n) R :=
  eval₂Hom C (fun p => if he : ∃ b, j b = p.1 then X (Classical.choose he,p.2) else 0)

@[simp] theorem restrict_C (r : R) : restrict R j n (C r) = C r := by simp [restrict]

include hj in
theorem restrict_X_at (b : B) (k : Fin n) :
    restrict R j n (X (j b,k)) = X (b,k) := by
  have he : ∃ b', j b' = j b := ⟨b,rfl⟩
  simp only [restrict, eval₂Hom_X', dif_pos he]
  rw [hj (Classical.choose_spec he)]

include hj in
theorem restrict_rename_at (b : B) (p : MvPolynomial (Fin n) R) :
    restrict R j n (rename (fun k => (j b,k)) p) = rename (fun k => (b,k)) p := by
  have he : (restrict R j n).comp (rename (fun k => (j b,k))).toRingHom =
      (rename (fun k => (b,k))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro k
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_X] using restrict_X_at j hj n b k
  exact RingHom.congr_fun he p

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (w : O → ℕ) (N : ℕ) (hw : ∀ o, 0 < w o)
  (hoff : ∀ o, o ∉ Set.range j → N < w o)
  (g : ℚ →+* R) (Q : ℚ) (hQ : Q ≠ 0)

include hs in
private theorem polynomial_of_degree_zero {d : ℕ}
    (μ : FiniteHomogeneousSymmetricR3.Shapes n d) (hd : d = 0) :
    HallLittlewoodIntegralBasisInputR3.polynomial h μ = 1 := by
  subst d
  exact HallLittlewoodDegreeZeroR6.polynomial_degree_zero h hs μ

include hs in
theorem restrict_normalizedBasis (i : Index w n N) :
    restrict R j n ((normalizedBasis h hb g w n N hw Q hQ i).val) =
      (normalizedBasis h hb g (w ∘ j) n N (fun b => hw (j b)) Q hQ
        (restrictIndex w n N j hj hoff i)).val := by
  have hscalar : CharacteristicBasisNormalizationR3.normalizingScalar (w ∘ j) Q
      (labels (w ∘ j) n N (restrictIndex w n N j hj hoff i)) =
      CharacteristicBasisNormalizationR3.normalizingScalar w Q (labels w n N i) := by
    unfold CharacteristicBasisNormalizationR3.normalizingScalar
    rw [weightedStatistic_restrictIndex]
  rw [normalizedBasis_val, normalizedBasis_val, hscalar]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, restrict_C, map_prod]
  congr 1
  symm
  apply Fintype.prod_of_injective j hj
  · intro o ho
    rw [polynomial_of_degree_zero n h hs (i.2 o)
      (degree_zero_of_large_weight w n N i o (hoff o ho)), map_one, map_one, map_one]
  · intro b
    rw [restrict_rename_at j hj n]
    rfl

include hs in
theorem coefficients_restrict
    (p : space R w n N) (q : space R (w ∘ j) n N)
    (hpq : restrict R j n p.val = q.val) (i : Index w n N) :
    (normalizedBasis h hb g w n N hw Q hQ).repr p i =
      (normalizedBasis h hb g (w ∘ j) n N (fun b => hw (j b)) Q hQ).repr q
        (restrictIndex w n N j hj hoff i) := by
  let e := restrictIndex w n N j hj hoff
  let Bn := normalizedBasis h hb g w n N hw Q hQ
  let Bm := normalizedBasis h hb g (w ∘ j) n N (fun b => hw (j b)) Q hQ
  have he := congrArg (fun v : space R w n N => restrict R j n v.val) (Bn.sum_repr p)
  simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
    map_sum, map_mul, restrict_C] at he
  simp only [Bn, restrict_normalizedBasis j hj n h hb hs w N hw hoff g Q hQ] at he
  rw [hpq] at he
  have hq : (∑ b : Index w n N, (Bn.repr p b) • Bm (e b)) = q := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul] using he
  have hc := congrArg (fun v : space R (w ∘ j) n N => Bm.repr v (e i)) hq
  have hc' : (∑ b : Index w n N, (Finsupp.single (e b) (Bn.repr p b)) (e i)) =
      Bm.repr q (e i) := by
    simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] using hc
  rw [Finset.sum_eq_single i] at hc'
  · simpa only [Finsupp.single_eq_same] using hc'
  · intro b _ hb
    exact Finsupp.single_eq_of_ne (fun he => hb
      ((restrictIndex_injective w n N j hj hoff) he.symm))
  · simp

end Feit.MultialphabetHLAlphabetRestrictionR6
