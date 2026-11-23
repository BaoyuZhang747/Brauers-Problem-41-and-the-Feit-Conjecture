import Feit.MultialphabetSupportProjectionR6
import Feit.FiniteDualScalarExpressionsR6

/-! Restrict the original finite Fourier sum to two distinct fixed scalar
alphabets. Its actual torus fibers are singletons, and norm inflation gives
the original minimal character's weight to the required power. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.TorusFourierSupportProjectionR6
open MvPolynomial MultialphabetSupportProjectionR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open ScalarOrbitTranslationR6

section Variables
variable {O : Type*} [Fintype O] [DecidableEq O]
  (R : Type*) [CommRing R] (n : ℕ)

theorem keepVariables_X (A : Finset O) (o : O) (j : Fin n) :
    keepVariables R n A (X (o,j)) = if o ∈ A then X (o,j) else 0 := by
  by_cases ho : o ∈ A
  · let v : {o : O // o ∈ A} × Fin n := (⟨o,ho⟩,j)
    have hx : (X (o,j) : MvPolynomial (O × Fin n) R) =
        rename (selectedVariable n A) (X v) := by rw [rename_X]; rfl
    rw [if_pos ho, keepVariables, AlgHom.comp_apply, hx,
      killCompl_rename_app, rename_X]
  · have hv : (o,j) ∉ Set.range (selectedVariable n A) :=
      fun h => ho ((mem_selectedVariable_range n A o j).mp h)
    simp only [keepVariables, AlgHom.comp_apply, killCompl, aeval_X,
      dif_neg hv, map_zero, if_neg ho]

end Variables

section Torus
variable {T : Type*} [CommGroup T] (φ : MulAut T)
  (n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)]
  {R : Type*} [CommRing R]

theorem keep_orbitPower (A : Finset (BoundedOrbits φ.toEquiv n))
    (o : BoundedOrbits φ.toEquiv n) (k : ℕ) (hk : 0 < k) :
    keepVariables R n A (orbitPower φ n o k) =
      if o ∈ A then orbitPower φ n o k else 0 := by
  simp only [orbitPower, map_sum, map_pow, keepVariables_X]
  by_cases ho : o ∈ A
  · simp only [if_pos ho]
  · simp only [if_neg ho, zero_pow (Nat.ne_of_gt hk), Finset.sum_const_zero]

theorem keep_fourierPower (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    [Fintype (fixedTorus φ r)] (A : Finset (BoundedOrbits φ.toEquiv n))
    (ξ : fixedTorus φ r →* Rˣ) :
    keepVariables R n A (fourierPower φ n r hr hrn ξ) =
      (-1:R)^(r-1) • ∑ y : fixedTorus φ r,
        if scalarOrbit φ n r hr hrn y ∈ A then
          (ξ y : R) • orbitPower φ n (scalarOrbit φ n r hr hrn y)
            (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn y)) else 0 := by
  rw [fourierPower, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  have hp : 0 < r / degree φ.toEquiv (scalarOrbit φ n r hr hrn y) :=
    Nat.div_pos (y.property.minimalPeriod_le hr) (y.property.minimalPeriod_pos hr)
  rw [map_smul, keep_orbitPower φ n A _ _ hp]
  split <;> simp_all only [smul_zero]

abbrev fixedAlphabet (hn : 1 ≤ n) (c : fixedTorus φ 1) : BoundedOrbits φ.toEquiv n :=
  scalarOrbit φ n 1 zero_lt_one hn c

def fixedPair (hn : 1 ≤ n) (c : fixedTorus φ 1) : Finset (BoundedOrbits φ.toEquiv n) :=
  {fixedAlphabet φ n hn c, fixedAlphabet φ n hn 1}

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem degree_fixedAlphabet (hn : 1 ≤ n) (c : fixedTorus φ 1) :
    degree φ.toEquiv (fixedAlphabet φ n hn c) = 1 := by
  change Function.minimalPeriod φ.toEquiv c.val = 1
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (fixed_one φ c)

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem scalarOrbit_eq_fixedAlphabet (hn : 1 ≤ n) (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (y : fixedTorus φ r) (c : fixedTorus φ 1) :
    scalarOrbit φ n r hr hrn y = fixedAlphabet φ n hn c ↔
      y = DivisorTorusPairingR4.inclusion φ 1 r (one_dvd _) c := by
  constructor
  · intro h
    apply Subtype.ext
    exact (Quotient.exact (s := Equiv.Perm.SameCycle.setoid φ.toEquiv)
      (congrArg Subtype.val h)).eq_of_right (fixed_one φ c)
  · rintro rfl
    apply Subtype.ext
    rfl

theorem keep_fourierPower_fixedPair (hn : 1 ≤ n) (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    [Fintype (fixedTorus φ r)] (c : fixedTorus φ 1) (hc : c ≠ 1)
    (ξ : fixedTorus φ r →* Rˣ) :
    keepVariables R n (fixedPair φ n hn c) (fourierPower φ n r hr hrn ξ) =
      (-1:R)^(r-1) •
        ((ξ (DivisorTorusPairingR4.inclusion φ 1 r (one_dvd _) c) : R) •
            orbitPower φ n (fixedAlphabet φ n hn c) r +
          orbitPower φ n (fixedAlphabet φ n hn 1) r) := by
  let z := DivisorTorusPairingR4.inclusion φ 1 r (one_dvd _) c
  have hz1 : z ≠ 1 := by
    intro h
    exact hc (Subtype.ext (congrArg (fun t : fixedTorus φ r => (t : T)) h))
  let f : fixedTorus φ r → MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R := fun y =>
    if scalarOrbit φ n r hr hrn y ∈ fixedPair φ n hn c then
      (ξ y : R) • orbitPower φ n (scalarOrbit φ n r hr hrn y)
        (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn y)) else 0
  have hs : (∑ y : fixedTorus φ r, f y) = f z + f 1 := by
    calc
      _ = ∑ y ∈ ({z,1} : Finset (fixedTorus φ r)), f y := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        have hyz : y ≠ z ∧ y ≠ 1 := by simpa only [Finset.mem_insert,
          Finset.mem_singleton, not_or] using hy
        have ho : scalarOrbit φ n r hr hrn y ∉ fixedPair φ n hn c := by
          simp only [fixedPair, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · exact hyz.1 ((scalarOrbit_eq_fixedAlphabet φ n hn r hr hrn y c).mp h)
          · apply hyz.2
            simpa only [map_one] using
              (scalarOrbit_eq_fixedAlphabet φ n hn r hr hrn y 1).mp h
        exact if_neg ho
      _ = _ := Finset.sum_pair hz1
  have hz : scalarOrbit φ n r hr hrn z = fixedAlphabet φ n hn c :=
    (scalarOrbit_eq_fixedAlphabet φ n hn r hr hrn z c).mpr rfl
  have h1 : scalarOrbit φ n r hr hrn 1 = fixedAlphabet φ n hn 1 :=
    (scalarOrbit_eq_fixedAlphabet φ n hn r hr hrn 1 1).mpr (map_one _).symm
  rw [keep_fourierPower]
  change (-1:R)^(r-1) • (∑ y, f y) = _
  rw [hs]
  simp only [f, hz, h1, fixedPair, Finset.mem_insert, Finset.mem_singleton,
    true_or, or_true, if_true, degree_fixedAlphabet, Nat.div_one,
    map_one, Units.val_one, one_smul, z]

end Torus

section Dual
open FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3 FiniteDualOrbitPowersR3
open FiniteTorusMinimalCharacterR3 FiniteTorusNormR3 FiniteDualScalarExpressionsR6
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  (n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1 ≤ n)

def twoAlphabetPower (c : fixedTorus φ 1) (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ :=
  if 0 < j ∧ FiniteTorusDualLabelsR3.degree φ m ℂ n o * j ≤ n then
    (-1:ℂ)^(FiniteTorusDualLabelsR3.degree φ m ℂ n o*j-1) •
      (orbitWeight L φ Q hφ hQ m hm n c o ^ j •
        orbitPower φ n (fixedAlphabet φ n hn c) (FiniteTorusDualLabelsR3.degree φ m ℂ n o*j) +
       orbitPower φ n (fixedAlphabet φ n hn 1) (FiniteTorusDualLabelsR3.degree φ m ℂ n o*j))
  else 0

theorem keep_power_fixedPair (c : fixedTorus φ 1) (hc : c ≠ 1)
    (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    keepVariables ℂ n (fixedPair φ n hn c) (power L φ Q hφ hQ m hm hfinite n o j) =
      twoAlphabetPower L φ Q hφ hQ m hm n hn c o j := by
  unfold power twoAlphabetPower
  split
  next hj =>
    let : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o*j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj.1)
    let : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o*j)) := Fintype.ofFinite _
    rw [keep_fourierPower_fixedPair φ n hn _ _ hj.2 c hc,
      inflate_apply, norm_inclusion_one, map_pow]
    rfl
  next hj => exact map_zero _

end Dual
end Feit.TorusFourierSupportProjectionR6
