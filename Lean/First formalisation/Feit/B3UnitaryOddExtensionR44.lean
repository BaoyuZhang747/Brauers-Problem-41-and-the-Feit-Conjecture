import Feit.B3UnitaryOriginalFieldR44
import Feit.B3UnitaryQuadraticFieldChoiceR44
import Feit.B3UnitaryEightPerfectR43

/-! All three lower-field cases of the original q=3(mod4) unitary route,
on the SAME rho, chosen extension X, Brauer model R and covering square.
The p=7(mod8) branch uses the quotient C8*Cp product. For p=3(mod8),
the original U4 no-order conclusion and the new native U5 argument select
CF4p or CF8; the latter uses the retained literal corrected SL3 block.
Every lower subgroup/line/field/matched pair is constructed. Original U4,
the paired same-field extension and geometric source identifications remain
explicit; six-character classification and full Aut stabilizer are separate.
The U5 deduction is a shorter equivalent conductor proof, not a claimed
line-for-line formalisation of the manuscript's quadratic enumeration. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3UnitaryOddExtensionR44
open Matrix
open scoped MatrixGroups
open E6CyclicSubgroupR38 B3UnitaryQuotientProductR44
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

theorem original_matched_cases
    {F K N S A E : Type*} [Field F] [Finite F] [Field K] [Finite K]
    [Group N] [Group S] [Group A] [Finite A] [Group E] [Finite E]
    (j : SL(2, K) × SL(2, F) →* N) (pi : N →* S)
    (hpiSurj : Function.Surjective pi)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hpi : ∀ n, pi n = 1 ↔ n = 1 ∨ n = j (diagonalHom (-1), 1))
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hFcard : Nat.card F = p) (hK : Nat.card K = p ^ 2)
    (hmod4 : p % 4 = 3)
    (hno : p % 8 = 3 → ∀ s : S, orderOf s ≠ 8 * p)
    (phi : MulAut S)
    (phiN : MulAut N) (hfieldSquare : ∀ n, pi (phiN n) = phi (pi n))
    {L0 T : Type*} [Field L0] [Algebra K L0] [CommGroup T]
    (coordinate : T ≃* (L0ˣ × L0ˣ)) (psi : MulAut T)
    (hFrobenius : ∀ t, coordinate (psi t) =
      SwappedFiniteFieldNorm.action p (coordinate t))
    (f : ℕ) (iota : fixedTorus psi f →* N)
    (hTd : ∀ d, iota (B3OriginalTorusCoordinatesR44.finiteDiagonal p hK
      coordinate psi hFrobenius f d) = j (diagonalHom d, 1))
    (hF : ∀ t, phiN (iota t) = iota (torusAutomorphism psi f t))
    (sigma : F →+* F)
    (hroot : ∀ u : F, phiN (j (1, SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd u))) =
      j (1, SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd (sigma u))))
    (hnoncomm : ¬ IsMulCommutative S)
    (S0 : Subgroup A) [S0.Normal] (e : S ≃* S0) (g : A)
    (hcomp : S0.IsComplement' (Subgroup.zpowers g))
    (haction : ∀ s : S, (e (phi s) : A) = g * (e s : A) * g⁻¹)
    (hcentral : Subgroup.centralizer (S0 : Set A) = ⊥)
    (rho : OrdinaryIrreducibleCharacter S0)
    (X : CharacterExtensions S0 (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)
    (hXField : X.val.field ≤ cyclotomicField (8 * p))
    (hfields : X.val.field = rho.field)
    (hdegree : Module.finrank ℚ rho.field ≤ 2)
    {D : Type*} [Group D] [Algebra F K]
    (block : GL B3UnitaryEightOriginalR43.Index F →* D)
    (theta : D →* OddOrthogonalSpinorTorusR34.SquareClasses F)
    (hSL3 : Group.IsPerfect (SpecialLinearGroup (Fin 3) F))
    (hblock : Function.Injective block)
    (omega : theta.ker →* S0) (homega : Function.Injective omega)
    (hprimeFixed : ∀ t : theta.ker, Commute g ((omega t : S0) : A))
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) 8)
    (cover : E →* A) (L : Subgroup E) [L.Normal] (spin : N ≃* L)
    (hcover : ∀ n : N, cover (spin n : E) = (e (pi n) : A)) :
    ∃ c : ℕ, (c = 8 * p ∨ c = 4 * p ∨ c = 8) ∧
    ∃ M : Subgroup A, M < S0 ∧
    ∃ hLN : L ≤ S0.comap cover,
    ∃ hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S0 hLN),
    ∃ P : CyclotomicMatchedPairData L ((CyclicNormCarrier.carrier M g).comap cover)
      (rho.pullback (MatchedSurjectivePullback.normalMap cover L S0 hLN) hsurj)
      (conjugationImage L),
      P.alpha.field = cyclotomicField c ∧
      P.upperDimension = r ∧ HEq P.upper (R.comp cover) ∧ P.lowerDimension = 1 := by
  have product_case (B : ℕ) (hB : B = 4 ∨ B = 8)
      (hresidue : B = 8 → p % 8 = 7)
      (hXF : X.val.field ≤ cyclotomicField (B * p)) :
      ∃ M : Subgroup A, M < S0 ∧
      ∃ hLN : L ≤ S0.comap cover,
      ∃ hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S0 hLN),
      ∃ P : CyclotomicMatchedPairData L ((CyclicNormCarrier.carrier M g).comap cover)
        (rho.pullback (MatchedSurjectivePullback.normalMap cover L S0 hLN) hsurj)
        (conjugationImage L),
        P.alpha.field = cyclotomicField (B * p) ∧
        P.upperDimension = r ∧ HEq P.upper (R.comp cover) ∧ P.lowerDimension = 1 := by
    obtain ⟨u,hu,M,hM,hproper,hLN,hsurj,P,hP⟩ :=
      B3UnitaryOriginalFieldR44.original_realization j pi hpiSurj hker hpi
        p B hp hodd hK hB hresidue phi phiN hfieldSquare coordinate psi hFrobenius
        f iota hTd hF sigma hroot hnoncomm S0 e g hcomp haction hcentral
        rho X R hR hXF cover L spin hcover
    exact ⟨M,hproper,hLN,hsurj,P,hP⟩
  have hres : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases hres with hres | hres
  · have hnoS0 (x : S0) : orderOf x ≠ 8 * p := by
      intro hx
      apply hno hres (e.symm x)
      exact (orderOf_injective e.symm.toMonoidHom e.symm.injective x).trans hx
    have hrho : rho.field ≤ cyclotomicField (8 * p) := by rw [← hfields]; exact hXField
    rcases B3UnitaryQuadraticFieldChoiceR44.field_choice rho p hp hdegree hrho hnoS0 with h4 | h8
    · refine ⟨4 * p, Or.inr (Or.inl rfl), ?_⟩
      exact product_case 4 (Or.inl rfl) (by omega) (by rw [hfields]; exact h4)
    · have hLN : L ≤ S0.comap cover := by
        intro x hx
        change cover x ∈ S0
        have he : cover x = (e (pi (spin.symm ⟨x,hx⟩)) : A) := by
          simpa only [spin.apply_symm_apply] using hcover (spin.symm ⟨x,hx⟩)
        rw [he]
        exact (e (pi (spin.symm ⟨x,hx⟩))).property
      have hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S0 hLN) := by
        intro y
        obtain ⟨n,hn⟩ := hpiSurj (e.symm y)
        refine ⟨spin n, ?_⟩
        apply Subtype.ext
        change cover (spin n : E) = (y : A)
        rw [hcover,hn,e.apply_symm_apply]
      have hnoncomm0 : ¬ IsMulCommutative S0 := by
        intro h
        letI : IsMulCommutative S0 := h
        apply hnoncomm
        refine ⟨⟨fun x y => ?_⟩⟩
        apply e.injective
        simpa only [map_mul] using mul_comm' (e x) (e y)
      have hXF : X.val.field ≤ cyclotomicField 8 := by rw [hfields]; exact h8
      obtain ⟨u,hu,ho,hproper,P,hP⟩ :=
        B3UnitaryEightPerfectR43.exists_original_eight_pair block theta hSL3
          S0 g omega homega hprimeFixed p hp hodd hFcard hK hblock hcomp
          hnoncomm0 hcentral zeta hzeta rho X R hR hXF cover L hLN hsurj
      exact ⟨8, Or.inr (Or.inr rfl), Subgroup.zpowers u,hproper,hLN,hsurj,P,hP⟩
  · exact ⟨8 * p, Or.inl rfl, product_case 8 (Or.inr rfl) (fun _ => hres) hXField⟩

end Feit.B3UnitaryOddExtensionR44
