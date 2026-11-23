import Feit.OriginalProperLeviInputsR43

/-! The actual g4 torus order removes the strict two-part premise from
the original proper-Levi raw data. The two cardinal formulas refer to
the same fixed groups, and the image uses the same rational conjugator.
All remaining ordinary-series and cohomological witnesses stay explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeG4OriginalTorusOrderR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient
open ClassicalCompactSupportInterfaceR8
open ExceptionalProperLeviOriginalConclusionR34

/-- The actual torus and ambient cardinal formulas force strict two-part order. -/
theorem two_part_lt {T S : Type*} [Group T] [Group S] [Finite S]
    (j : T →* S) (hj : Function.Injective j) (r : ℕ) (hr : 0 < r)
    (hT : Nat.card T = (2^r - 1)^2)
    (hS : Nat.card S = (2^r)^12 * ((2^r)^6 + 1) * ((2^r)^4 - 1) *
      ((2^r)^3 + 1) * (2^r - 1)) :
    (Nat.card j.range).factorization 2 < (Nat.card S).factorization 2 := by
  have hQeven : Even (2^r) := (by decide : Even (2 : ℕ)).pow_of_ne_zero hr.ne'
  have hQpos : 0 < (2 : ℕ)^r := pow_pos (by decide) r
  have hodd : Odd (2^r - 1) := Nat.Even.sub_odd hQpos hQeven (by decide)
  have hnot : ¬ 2 ∣ (2^r - 1)^2 := by
    intro hd
    exact (Nat.not_even_iff_odd.mpr hodd.pow) (even_iff_two_dvd.mpr hd)
  have hcard : Nat.card j.range = (2^r - 1)^2 :=
    (Nat.card_congr (Equiv.ofInjective j hj)).symm.trans hT
  have hSeven : Even (Nat.card S) := by
    rw [hS]
    exact ((((hQeven.pow_of_ne_zero (by decide : 12 ≠ 0)).mul_right _).mul_right _).mul_right _).mul_right _
  rw [hcard, Nat.factorization_eq_zero_of_not_dvd hnot]
  exact Nat.prime_two.factorization_pos_of_dvd Nat.card_pos.ne' hSeven.two_dvd

variable (k : Type) [Field k]
variable {H G : Grp (Over (Spec (CommRingCat.of k)))}

/-- Transport the same actual torus cardinality through the rational conjugated inclusion. -/
theorem conjugated_two_part_lt (i : H ⟶ G) [Mono i.hom.hom]
    (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F)
    [Finite (fixedPoints k F)] (h : base k ⟶ G.X) (hf : pointEnd k F h = h)
    (r : ℕ) (hr : 0 < r) (hT : Nat.card (fixedPoints k FH) = (2^r - 1)^2)
    (hS : Nat.card (fixedPoints k F) = (2^r)^12 * ((2^r)^6 + 1) *
      ((2^r)^4 - 1) * ((2^r)^3 + 1) * (2^r - 1)) :
    (Nat.card (conjugatedFixedMap k i FH F hF h hf).range).factorization 2 <
      (Nat.card (fixedPoints k F)).factorization 2 := by
  exact two_part_lt (conjugatedFixedMap k i FH F hF h hf)
    (conjugatedFixedMap_injective k i FH F hF h hf) r hr hT hS

/-- Insert the derived inequality into the same original ordinary/cohomological data.
The supplied existential is literally RawOriginalData with only that conjunct removed. -/
theorem original_raw_data (i : H ⟶ G) [Mono i.hom.hom]
    (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F)
    [Fintype (fixedPoints k F)] (h : base k ⟶ G.X) (hf : pointEnd k F h = h)
    (r : ℕ) (hr : 0 < r) (hT : Nat.card (fixedPoints k FH) = (2^r - 1)^2)
    (hS : Nat.card (fixedPoints k F) = (2^r)^12 * ((2^r)^6 + 1) *
      ((2^r)^4 - 1) * ((2^r)^3 + 1) * (2^r - 1))
    (phi : MulAut (fixedPoints k F)) (chi : Irr (fixedPoints k F))
    (hdata :
  let L := (conjugatedFixedMap k i FH F hF h hf).range
  let psi := phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
  let N := normal psi
  let H := CyclicLiftQuotientR14.carrier psi L 1
  let chiN := normalCharacter psi chi
  ∃ (C : PublishedCompactSupport k 2) (X : Geometry k) (ell : CoefficientPrime 2)
    (action : OddDualityFiberGeometryR2.Ambient N H →* Aut X.obj)
    (R : (N.subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf H))) (s d : ℕ),
    IntegerTraceInput C ∧
    (∃! theta : Irr (N.subgroupOf H), theta ∈ series ∧
      ∀ n, chiN n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
    (∀ (a : H) (theta : Irr (N.subgroupOf H)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf H) a) theta ∈ series) ∧
    (∀ (a : H) (theta : Irr (N.subgroupOf H)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) a) theta).closureValue n =
        R theta.closureValue (conjugationAction N a.val n)) ∧
    (∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n)) ∧
    (∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell action
          (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ))) :
    RawOriginalData phi chi (conjugatedFixedMap k i FH F hF h hf).range k 2 := by
  rcases hdata with ⟨C, X, ell, action, R, series, s, d, hint, hrest⟩
  exact ⟨C, X, ell, action, R, series, s, d, hint,
    conjugated_two_part_lt k i FH F hF h hf r hr hT hS, hrest⟩

end Feit.ReeG4OriginalTorusOrderR57
