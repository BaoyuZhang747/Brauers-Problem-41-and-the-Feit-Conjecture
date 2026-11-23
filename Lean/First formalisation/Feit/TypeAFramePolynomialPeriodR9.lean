import Feit.TypeAFiniteFramePeriodR9

/-! Literal transport of an all-algebra positive coefficient period through
actual finite matrix frames. Bare period and frame fixedness are explicit in
the generic lemma; the finite-field wrapper derives the latter uniformly. -/
noncomputable section
namespace Feit.TypeAFramePolynomialPeriodR9
open Matrix
variable (J I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (A : Type) [CommRing A] [Algebra L A]

def coefficient (t : ℕ) (g : J → GeneralLinearGroup I A) : J → GeneralLinearGroup I A :=
  fun j => GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L p t A) (g j)

theorem coefficient_zero (g : J → GeneralLinearGroup I A) : coefficient J I L p A 0 g=g := by
  funext j
  apply Units.ext
  ext i l
  change (g j).val i l ^ (p^0)=(g j).val i l
  simp

theorem coefficient_add (t u : ℕ) (g : J → GeneralLinearGroup I A) :
    coefficient J I L p A t (coefficient J I L p A u g)=
      coefficient J I L p A (t+u) g := by
  funext j
  apply Units.ext
  ext i l
  change ((g j).val i l ^ (p^u))^(p^t)=(g j).val i l^(p^(t+u))
  rw [←pow_mul,pow_add,Nat.mul_comm (p^u) (p^t)]

theorem coefficient_iterate (t n : ℕ) (g : J → GeneralLinearGroup I A) :
    (coefficient J I L p A t)^[n] g=coefficient J I L p A (t*n) g := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Function.iterate_zero_apply] using
      (coefficient_zero J I L p A g).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,coefficient_add]
    congr 1
    simp only [Nat.mul_succ,Nat.add_comm]

/-- Coordinate conjugation by the actual base-changed frames. -/
def frameConjugation (H : J → GeneralLinearGroup I L)
    (g : J → GeneralLinearGroup I A) : J → GeneralLinearGroup I A :=
  fun j => GeneralLinearGroup.map (algebraMap L A) (H j)*g j*
    (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹

theorem frameConjugation_surjective (H : J → GeneralLinearGroup I L) :
    Function.Surjective (frameConjugation J I L A H) := by
  intro g
  refine ⟨fun j => (GeneralLinearGroup.map (algebraMap L A) (H j))⁻¹*g j*
    GeneralLinearGroup.map (algebraMap L A) (H j),?_⟩
  funext j
  dsimp [frameConjugation]
  group

theorem coefficient_frameConjugation (H : J → GeneralLinearGroup I L) (t : ℕ)
    (hH : ∀j, GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L p t A)
      (GeneralLinearGroup.map (algebraMap L A) (H j))=
      GeneralLinearGroup.map (algebraMap L A) (H j))
    (g : J → GeneralLinearGroup I A) :
    coefficient J I L p A t (frameConjugation J I L A H g)=
      frameConjugation J I L A H (coefficient J I L p A t g) := by
  funext j
  dsimp [coefficient,frameConjugation]
  rw [map_mul,map_mul,map_inv,hH]

/-- A common multiple transports a bare period and removes the frame conjugation. -/
theorem conjugated_period (H : J → GeneralLinearGroup I L)
    (bare phi : (J → GeneralLinearGroup I A) → (J → GeneralLinearGroup I A))
    (m t d : ℕ)
    (hbare : ∀g, bare^[m] g=coefficient J I L p A t g)
    (hframes : ∀j, GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L p d A)
      (GeneralLinearGroup.map (algebraMap L A) (H j))=
      GeneralLinearGroup.map (algebraMap L A) (H j))
    (hsquare : ∀g, phi (frameConjugation J I L A H g)=
      frameConjugation J I L A H (bare g)) :
    ∀g, phi^[m*d] g=coefficient J I L p A (t*d) g := by
  have hf : coefficient J I L p A d (fun j => GeneralLinearGroup.map (algebraMap L A) (H j))=
      (fun j => GeneralLinearGroup.map (algebraMap L A) (H j)) := funext hframes
  have ht : coefficient J I L p A (t*d)
      (fun j => GeneralLinearGroup.map (algebraMap L A) (H j))=
      (fun j => GeneralLinearGroup.map (algebraMap L A) (H j)) := by
    rw [Nat.mul_comm t d,←coefficient_iterate]
    exact Function.iterate_fixed hf t
  have hb : bare^[m*d]=coefficient J I L p A (t*d) := by
    rw [Function.iterate_mul,show bare^[m]=coefficient J I L p A t from funext hbare]
    funext g
    exact coefficient_iterate J I L p A t d g
  have hs : Function.Semiconj (frameConjugation J I L A H) bare phi :=
    fun g => (hsquare g).symm
  intro g
  obtain ⟨x,rfl⟩ := frameConjugation_surjective J I L A H g
  rw [←hs.iterate_right (m*d) x,hb]
  exact (coefficient_frameConjugation J I L p A H (t*d) (fun j => congrFun ht j) x).symm

/-- Finite algebraicity supplies the frame period, before any test algebra is chosen. -/
theorem exists_positive_power (F : Type) [Field F] [Finite F]
    [Algebra F L] [Algebra.IsAlgebraic F L] [Finite J]
    (H : J → GeneralLinearGroup I L)
    (bare phi : (A : Type) → [CommRing A] → [Algebra L A] →
      (J → GeneralLinearGroup I A) → (J → GeneralLinearGroup I A))
    (m t : ℕ) (hm : 0<m) (ht : 0<t)
    (hbare : ∀ (A : Type) [CommRing A] [Algebra L A], ∀g,
      (bare A)^[m] g=coefficient J I L p A t g)
    (hsquare : ∀ (A : Type) [CommRing A] [Algebra L A], ∀g,
      phi A (frameConjugation J I L A H g)=frameConjugation J I L A H (bare A g)) :
    ∃ m' t' : ℕ, 0<m' ∧ 0<t' ∧ ∀ (A : Type) [CommRing A] [Algebra L A], ∀g,
      (phi A)^[m'] g=coefficient J I L p A t' g := by
  obtain ⟨d,hd,hH⟩ := TypeAFiniteFramePeriodR9.exists_all_algebra_frame_period F L p J I H
  refine ⟨m*d,t*d,Nat.mul_pos hm hd,Nat.mul_pos ht hd,?_⟩
  intro A _ _ g
  exact conjugated_period J I L p A H (bare A) (phi A) m t d (hbare A) (hH A) (hsquare A) g

end Feit.TypeAFramePolynomialPeriodR9
