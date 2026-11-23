import Feit.OddDOriginalY0FactorFrobeniusR66
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group

/-! The literal original y=0 inverter, in the same normalized Clifford basis.
The Spin word is uPlus^(c mod 2) times the ordered second plane vectors.
Only normalized squares, indexed orthogonality and its actual Spin membership
are inputs. Inversion, commutation and fixedness are derived below.

The Spin word is fixed by positive Fq. It need not be fixed by the rational
twist on Spin: its central sign disappears only under the actual piSC.
The result concerns the same projected SO/adjoint element and the same F/sDual.
Actual cover/model identification, A1 membership/projection, A5-A6 pairing,
selected regular-embedding lift and all y1/g statements remain separate. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalY0RationalInverterR66

private theorem move_word
    {K A I : Type*} [Field K] [Ring A] [Algebra K A]
    (v : I → A) (e : I → ℕ) (L : List I) (w : A) :
    (∀ i ∈ L, v i * w = algebraMap K A ((-1 : K) ^ e i) * w * v i) →
    (L.map v).prod * w =
      algebraMap K A ((-1 : K) ^ (L.map e).sum) * w * (L.map v).prod := by
  induction L with
  | nil => intro _; simp
  | cons i L ih =>
    intro h
    have hi := h i (List.mem_cons_self ..)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      (v i * (L.map v).prod) * w = v i * ((L.map v).prod * w) := mul_assoc ..
      _ = v i * (algebraMap K A ((-1 : K) ^ (L.map e).sum) * w * (L.map v).prod) := by rw [ht]
      _ = (v i * algebraMap K A ((-1 : K) ^ (L.map e).sum)) * w * (L.map v).prod := by
        simp only [mul_assoc]
      _ = (algebraMap K A ((-1 : K) ^ (L.map e).sum) * v i) * w * (L.map v).prod := by
        rw [(Algebra.commutes ((-1 : K) ^ (L.map e).sum) (v i)).symm]
      _ = algebraMap K A ((-1 : K) ^ (L.map e).sum) * (v i * w) * (L.map v).prod := by
        simp only [mul_assoc]
      _ = algebraMap K A ((-1 : K) ^ (L.map e).sum) *
          (algebraMap K A ((-1 : K) ^ e i) * w * v i) * (L.map v).prod := by rw [hi]
      _ = (algebraMap K A ((-1 : K) ^ (L.map e).sum) * algebraMap K A ((-1 : K) ^ e i)) *
          w * (v i * (L.map v).prod) := by simp only [mul_assoc]
      _ = (algebraMap K A ((-1 : K) ^ e i) * algebraMap K A ((-1 : K) ^ (L.map e).sum)) *
          w * (v i * (L.map v).prod) := by
        rw [(Algebra.commutes ((-1 : K) ^ (L.map e).sum)
          (algebraMap K A ((-1 : K) ^ e i)))]
      _ = algebraMap K A ((-1 : K) ^ (e i + (L.map e).sum)) * w *
          (v i * (L.map v).prod) := by rw [pow_add, map_mul]

private theorem scalar_product
    {K A : Type*} [Field K] [Ring A] [Algebra K A] (t : K) (u v : A) :
    (algebraMap K A t * u) * (algebraMap K A t * v) =
      (algebraMap K A t * algebraMap K A t) * (u * v) := by
  calc
    _ = algebraMap K A t * (u * algebraMap K A t) * v := by simp only [mul_assoc]
    _ = algebraMap K A t * (algebraMap K A t * u) * v := by
      rw [(Algebra.commutes t u).symm]
    _ = _ := by simp only [mul_assoc]

private theorem conjugate_of_move
    {A H : Type*} [Monoid A] [Group H]
    (cliff : H →* A) (hinj : Function.Injective cliff) (b t t' : H)
    (h : cliff b * cliff t = cliff t' * cliff b) : b * t * b⁻¹ = t' := by
  apply hinj
  rw [map_mul, map_mul, h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/- Source-only private fragment for the original h-prime construction.
Host imports must supply List.prod, algebraMap and the omega tactic.
No prior module's private declaration is called. -/
private theorem hprime_commute_prod {M : Type*} [Monoid M]
    (x : M) (L : List M) :
    (∀ v ∈ L, x * v = v * x) → x * L.prod = L.prod * x := by
  induction L with
  | nil => intro _; simp
  | cons v L ih =>
      intro h
      have htail := ih (fun w hw => h w (by simp only [List.mem_cons]; exact Or.inr hw))
      simp only [List.prod_cons]
      calc
        x * (v * L.prod) = (x * v) * L.prod := (mul_assoc _ _ _).symm
        _ = (v * x) * L.prod := by rw [h v (by simp)]
        _ = v * (x * L.prod) := mul_assoc _ _ _
        _ = v * (L.prod * x) := by rw [htail]
        _ = (v * L.prod) * x := (mul_assoc _ _ _).symm

private theorem hprime_pair_square {A : Type*} [Ring A]
    (u v : A) (hu : u * u = 1) (hv : v * v = 1)
    (huv : u * v = -(v * u)) : (u * v) * (u * v) = -1 := by
  have hvu : v * u = -(u * v) := by
    calc
      v * u = -(-(v * u)) := (neg_neg _).symm
      _ = -(u * v) := congrArg Neg.neg huv.symm
  calc
    (u * v) * (u * v) = u * (v * u) * v := by simp only [mul_assoc]
    _ = u * (-(u * v)) * v := by rw [hvu]
    _ = -((u * u) * (v * v)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [hu, hv, one_mul]

private theorem hprime_pair_commute {A : Type*} [Ring A]
    (u v x : A) (hux : u * x = -(x * u)) (hvx : v * x = -(x * v)) :
    (u * v) * x = x * (u * v) := by
  calc
    (u * v) * x = u * (v * x) := mul_assoc _ _ _
    _ = u * (-(x * v)) := by rw [hvx]
    _ = -((u * x) * v) := by simp only [mul_neg, mul_assoc]
    _ = -((-(x * u)) * v) := by rw [hux]
    _ = x * (u * v) := by simp only [neg_mul, neg_neg, mul_assoc]

private theorem even_word_square {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a : ℕ) (L : List A) (hlen : L.length = 2 * a)
    (hsq : ∀ v ∈ L, v * v = 1)
    (hanti : L.Pairwise (fun u v => u * v = -(v * u))) :
    L.prod * L.prod = algebraMap K A ((-1 : K) ^ a) := by
  induction a generalizing L with
  | zero =>
      have hL : L = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst L
      simp
  | succ a ih =>
      cases L with
      | nil => simp at hlen
      | cons u L =>
          cases L with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons v L =>
              have hlenL : L.length = 2 * a := by
                simp only [List.length_cons] at hlen
                omega
              rcases List.pairwise_cons.mp hanti with ⟨huAll, hvL⟩
              rcases List.pairwise_cons.mp hvL with ⟨hvAll, hantiL⟩
              have hu : u * u = 1 := hsq u (by simp)
              have hv : v * v = 1 := hsq v (by simp)
              have huv : u * v = -(v * u) := huAll v (by simp)
              have hsqL : ∀ x ∈ L, x * x = 1 := by
                intro x hx
                exact hsq x (by simp only [List.mem_cons]; exact Or.inr (Or.inr hx))
              have htailSquare := ih L hlenL hsqL hantiL
              have hcomm : (u * v) * L.prod = L.prod * (u * v) :=
                hprime_commute_prod (u * v) L (by
                  intro x hx
                  exact hprime_pair_commute u v x
                    (huAll x (by simp only [List.mem_cons]; exact Or.inr hx)) (hvAll x hx))
              calc
                (u :: v :: L).prod * (u :: v :: L).prod =
                    ((u * v) * L.prod) * ((u * v) * L.prod) := by
                      simp only [List.prod_cons, mul_assoc]
                _ = ((u * v) * (u * v)) * (L.prod * L.prod) := by
                      calc
                        ((u * v) * L.prod) * ((u * v) * L.prod) =
                            (u * v) * ((L.prod * (u * v)) * L.prod) := by
                              simp only [mul_assoc]
                        _ = (u * v) * (((u * v) * L.prod) * L.prod) := by rw [← hcomm]
                        _ = ((u * v) * (u * v)) * (L.prod * L.prod) := by
                              simp only [mul_assoc]
                _ = (-1 : A) * algebraMap K A ((-1 : K) ^ a) := by
                      rw [hprime_pair_square u v hu hv huv, htailSquare]
                _ = algebraMap K A ((-1 : K) ^ (a + 1)) := by
                      simp only [pow_succ, map_mul, map_neg, map_one, neg_one_mul, mul_neg_one]


private theorem inverse_product
    {H : Type*} [Group H] (L : List H) :
    L.Pairwise Commute → (L.map Inv.inv).prod = L.prod⁻¹ := by
  induction L with
  | nil => intro _; simp
  | cons x L ih =>
    intro h
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    have hc : Commute x L.prod :=
      hprime_commute_prod x L (fun y hy => (hx y hy).eq)
    simp only [List.map_cons, List.prod_cons, ih ht, mul_inv_rev]
    exact hc.inv_inv.eq

/-- The SAME literal h-prime is a rational inverter of the original parameter.
Indexed anticommutation includes every distinct position in each basis block;
cross-block relations include every pair, so duplicate-index ambiguity is absent.
The projected fixedness is proved after killing the actual central scalar. -/
theorem original_y0_rational_inverter
    {K : Type*} [Field K] (p f : ℕ) [ExpChar K p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f))
    {A : Type*} [Ring A] [Algebra K A] {H : Type*} [Group H]
    (cliff : H →* A) (hCliff : Function.Injective cliff)
    (zDual : Subgroup.center H) (hScalar : cliff (zDual : H) = -1)
    (s c : ℕ) (first : Fin (2 * s ^ 2))
    (uPlus : A) (M : Fin (2 * s ^ 2) → A) (E J : Fin c → A)
    (hPlusSquare : uPlus * uPlus = 1)
    (hMSquare : ∀ i, M i * M i = 1)
    (hESquare : ∀ i, E i * E i = 1) (hJSquare : ∀ i, J i * J i = 1)
    (hMM : ∀ i j, i ≠ j → M i * M j = -(M j * M i))
    (hEE : ∀ i j, i ≠ j → E i * E j = -(E j * E i))
    (hJJ : ∀ i j, i ≠ j → J i * J j = -(J j * J i))
    (hEJ : ∀ i j, E i * J j = -(J j * E i))
    (hME : ∀ i j, M i * E j = -(E j * M i))
    (hMJ : ∀ i j, M i * J j = -(J j * M i))
    (hPlusM : ∀ i, uPlus * M i = -(M i * uPlus))
    (hPlusE : ∀ i, uPlus * E i = -(E i * uPlus))
    (hPlusJ : ∀ i, uPlus * J i = -(J i * uPlus))
    (b T bPrime : H) (R : Fin c → H)
    (hB : cliff b = uPlus * M first)
    (hT : cliff T = (List.ofFn M).prod)
    (hPrime : cliff bPrime = uPlus ^ (c % 2) * (List.ofFn J).prod)
    (hFactor : ∀ j, cliff (R j) = algebraMap K A ((ζ + ζ⁻¹)⁻¹) * (1 + E j * J j))
    (Fq : H →* H) (Phi : A →+* A)
    (hIntertwine : ∀ h, cliff (Fq h) = Phi (cliff h))
    (hFPlus : Phi uPlus = uPlus) (hFJ : ∀ j, Phi (J j) = J j)
    {D : Type*} [Group D] (piSC : H →* D)
    (hPiScalar : piSC (zDual : H) = 1)
    (FqBar : D →* D) (hCoverSquare : ∀ h, piSC (Fq h) = FqBar (piSC h))
    (x : ℕ) (F : D →* D) (sDual : D) :
    let a := s ^ 2
    let S := T * (List.ofFn R).prod
    let hPrimeBar := piSC bPrime
    let kBar := MulAut.conj (piSC b)
    let r := ((p ^ f - 1) / 2) % 2
    let F0Bar := (kBar ^ (a * r)).toMonoidHom.comp FqBar
    let FxBar := (kBar ^ x).toMonoidHom.comp F0Bar
    ∀ (hProjection : piSC S = sDual) (hActualF : F = FxBar),
      Commute hPrimeBar (piSC b) ∧ F0Bar hPrimeBar = hPrimeBar ∧
      F hPrimeBar = hPrimeBar ∧ hPrimeBar * sDual * hPrimeBar⁻¹ = sDual⁻¹ := by
  intro a S hPrimeBar kBar r F0Bar FxBar hProjection hActualF
  let d := ζ + ζ⁻¹
  let C : A := algebraMap K A d⁻¹
  let w (j : Fin c) : A := E j * J j
  have hd := OddDOriginalY0FactorFrobeniusR66.original_eighth_root_frobenius p f ζ hζ hq
  have hd2 : d ^ 2 = 2 := hd.1
  have hdne : d ≠ 0 := hd.2.1
  have hsignEven : algebraMap K A ((-1 : K) ^ (2 * s ^ 2)) = 1 := by
    rw [pow_mul]
    norm_num
  have hreverse {u v : A} (h : u * v = -(v * u)) : v * u = -(u * v) := by
    have hn := congrArg Neg.neg h
    simpa only [neg_neg] using hn.symm
  have hMmove (v : A) (hv : ∀ i, M i * v = -(v * M i)) :
      cliff T * v = v * cliff T := by
    have hm := move_word (K := K) M (fun _ => 1) (List.ofFn id) v (by
      intro i hi
      simpa only [pow_one, map_neg, map_one, neg_one_mul, neg_mul, one_mul] using hv i)
    simpa only [List.map_ofFn, Function.comp_def, id_eq, List.sum_ofFn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, mul_one, hsignEven, one_mul, hT] using hm
  have hMT : Commute uPlus (cliff T) := by
    exact (hMmove uPlus (fun i => hreverse (hPlusM i))).symm
  have hJT : ∀ j, Commute (J j) (cliff T) := by
    intro j
    exact (hMmove (J j) (fun i => hMJ i j)).symm
  have hConjT : bPrime * T * bPrime⁻¹ = T := by
    apply conjugate_of_move cliff hCliff
    rw [hPrime]
    have hj := hprime_commute_prod (cliff T) (List.ofFn J) (by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact (hJT j).eq.symm)
    have hp := hMT.pow_left (c % 2)
    calc
      _ = uPlus ^ (c % 2) * ((List.ofFn J).prod * cliff T) := mul_assoc ..
      _ = uPlus ^ (c % 2) * (cliff T * (List.ofFn J).prod) := by rw [hj]
      _ = cliff T * (uPlus ^ (c % 2) * (List.ofFn J).prod) := by rw [← mul_assoc, hp.eq, mul_assoc]
  have hwSq : ∀ j, w j * w j = -1 := by
    intro j
    exact hprime_pair_square (E j) (J j) (hESquare j) (hJSquare j) (hEJ j j)
  have hC2 : (C * C) * (2 : A) = 1 := by
    have htwo : algebraMap K A (2 : K) = (2 : A) := map_ofNat (algebraMap K A) 2
    change (algebraMap K A d⁻¹ * algebraMap K A d⁻¹) * (2 : A) = 1
    rw [← htwo, ← map_mul, ← map_mul, ← hd2]
    have he : d⁻¹ * d⁻¹ * d ^ 2 = 1 := by field_simp [hdne]
    rw [he, map_one]
  have hFactorInv : ∀ j, cliff ((R j)⁻¹) = C * (1 - w j) := by
    intro j
    have hprod : cliff (R j) * (C * (1 - w j)) = 1 := by
      rw [hFactor]
      change (C * (1 + w j)) * (C * (1 - w j)) = 1
      rw [scalar_product]
      have hw : (1 + w j) * (1 - w j) = (2 : A) := by
        calc
          _ = 1 - w j * w j := by noncomm_ring
          _ = 2 := by rw [hwSq]; norm_num
      rw [hw, hC2]
    calc
      cliff ((R j)⁻¹) = cliff ((R j)⁻¹) * (cliff (R j) * (C * (1 - w j))) := by rw [hprod, mul_one]
      _ = C * (1 - w j) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hJw : ∀ j k, J k * w j =
      algebraMap K A ((-1 : K) ^ (if k = j then 1 else 0)) * w j * J k := by
    intro j k
    by_cases hkj : k = j
    · subst k
      simp only [if_pos rfl, ite_true, pow_one, map_neg, map_one, neg_one_mul]
      change J j * (E j * J j) = -(E j * J j) * J j
      rw [← mul_assoc, hreverse (hEJ j j)]
    · have he : E j * J k = -(J k * E j) := hEJ j k
      have hj : J j * J k = -(J k * J j) := hJJ j k (Ne.symm hkj)
      have hc := hprime_pair_commute (E j) (J j) (J k) he hj
      simpa only [if_neg hkj, pow_zero, map_one, one_mul, w] using hc.symm
  have hWordW : ∀ j, (List.ofFn J).prod * w j = -(w j * (List.ofFn J).prod) := by
    intro j
    have hm := move_word (K := K) J (fun k => if k = j then 1 else 0) (List.ofFn id) (w j)
      (fun k hk => hJw j k)
    simpa only [List.map_ofFn, Function.comp_def, id_eq, List.sum_ofFn,
      Fintype.sum_ite_eq', pow_one, map_neg, map_one, neg_one_mul, neg_mul, one_mul] using hm
  have hPrimeW : ∀ j, cliff bPrime * w j = -(w j * cliff bPrime) := by
    intro j
    have hu : Commute uPlus (w j) :=
      (hprime_pair_commute (E j) (J j) uPlus (hreverse (hPlusE j)) (hreverse (hPlusJ j))).symm
    have hp := hu.pow_left (c % 2)
    rw [hPrime, mul_assoc, hWordW]
    calc
      _ = -((uPlus ^ (c % 2) * w j) * (List.ofFn J).prod) := by noncomm_ring
      _ = -(w j * (uPlus ^ (c % 2) * (List.ofFn J).prod)) := by rw [hp.eq]; simp only [mul_assoc]
  have hConjR : ∀ j, bPrime * R j * bPrime⁻¹ = (R j)⁻¹ := by
    intro j
    apply conjugate_of_move cliff hCliff
    rw [hFactor, hFactorInv]
    change cliff bPrime * (C * (1 + w j)) = (C * (1 - w j)) * cliff bPrime
    calc
      _ = C * (cliff bPrime * (1 + w j)) := by
        rw [← mul_assoc, (Algebra.commutes d⁻¹ (cliff bPrime)).symm, mul_assoc]
      _ = C * ((1 - w j) * cliff bPrime) := by
        congr 1
        rw [mul_add, mul_one, hPrimeW]
        noncomm_ring
      _ = _ := (mul_assoc ..).symm
  have hMMlist : (List.ofFn M).Pairwise (fun u v => u * v = -(v * u)) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hMM i j (ne_of_lt hij)
  have hT2 : T * T = (zDual : H) ^ a := by
    apply hCliff
    rw [map_mul, map_pow, hT, hScalar]
    have he := even_word_square (K := K) a (List.ofFn M) (by simp [a])
      (by intro v hv; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv; exact hMSquare i) hMMlist
    simpa only [map_pow, map_neg, map_one] using he
  have hWW : ∀ i j, w i * w j = w j * w i := by
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    have he := hprime_pair_commute (E i) (J i) (E j) (hEE i j hij) (hreverse (hEJ j i))
    have hj := hprime_pair_commute (E i) (J i) (J j) (hEJ i j) (hJJ i j hij)
    change w i * (E j * J j) = (E j * J j) * w i
    rw [← mul_assoc, he, mul_assoc, hj]
    simp only [w, mul_assoc]
  have hRR : ∀ i j, Commute (R i) (R j) := by
    intro i j
    apply hCliff
    rw [map_mul, map_mul, hFactor, hFactor]
    change (C * (1 + w i)) * (C * (1 + w j)) = (C * (1 + w j)) * (C * (1 + w i))
    rw [scalar_product, scalar_product]
    congr 1
    calc
      _ = 1 + w i + w j + w i * w j := by noncomm_ring
      _ = (1 + w j) * (1 + w i) := by rw [hWW]; noncomm_ring
  have hTR : ∀ j, Commute T (R j) := by
    intro j
    have he := hMmove (E j) (fun i => hME i j)
    have hj := hMmove (J j) (fun i => hMJ i j)
    have hw : cliff T * w j = w j * cliff T := by
      change cliff T * (E j * J j) = (E j * J j) * cliff T
      rw [← mul_assoc, he, mul_assoc, hj]
      simp only [mul_assoc]
    apply hCliff
    rw [map_mul, map_mul, hFactor]
    change cliff T * (C * (1 + w j)) = (C * (1 + w j)) * cliff T
    calc
      cliff T * (C * (1 + w j)) = C * (cliff T * (1 + w j)) := by
        rw [← mul_assoc, (Algebra.commutes d⁻¹ (cliff T)).symm, mul_assoc]
      _ = C * ((1 + w j) * cliff T) := by
        congr 1
        rw [mul_add, mul_one, hw]
        noncomm_ring
      _ = (C * (1 + w j)) * cliff T := (mul_assoc ..).symm
  let P := (List.ofFn R).prod
  have hTP : Commute T P := hprime_commute_prod T (List.ofFn R) (by
    intro t ht; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht; exact (hTR j).eq)
  have hRlist : (List.ofFn R).Pairwise Commute := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hRR i j
  have hConjP : bPrime * P * bPrime⁻¹ = P⁻¹ := by
    have hm : (List.ofFn R).map (MulAut.conj bPrime) = (List.ofFn R).map Inv.inv := by
      apply List.map_congr_left
      intro t ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      exact hConjR j
    change (MulAut.conj bPrime) (List.ofFn R).prod = _
    rw [map_list_prod, hm, inverse_product _ hRlist]
  have hConjS : bPrime * S * bPrime⁻¹ = (zDual : H) ^ a * S⁻¹ := by
    have hTi : T = (zDual : H) ^ a * T⁻¹ := by
      calc
        T = (T * T) * T⁻¹ := by group
        _ = _ := by rw [hT2]
    change (MulAut.conj bPrime) (T * P) = _
    rw [map_mul, show (MulAut.conj bPrime) T = T from hConjT,
      show (MulAut.conj bPrime) P = P⁻¹ from hConjP, hTi]
    change ((zDual : H) ^ a * T⁻¹) * P⁻¹ = (zDual : H) ^ a * (T * P)⁻¹
    rw [mul_assoc, hTP.inv_inv.eq, mul_inv_rev]
  have hJB : (List.ofFn J).prod * cliff b = cliff b * (List.ofFn J).prod := by
    exact (hprime_commute_prod (cliff b) (List.ofFn J) (by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      rw [hB]
      exact hprime_pair_commute uPlus (M first) (J j) (hPlusJ j) (hMJ first j))).symm
  have hUB : uPlus * cliff b = -(cliff b * uPlus) := by
    rw [hB]
    have hr := hreverse (hPlusM first)
    calc
      uPlus * (uPlus * M first) = (uPlus * uPlus) * M first := (mul_assoc ..).symm
      _ = M first := by rw [hPlusSquare, one_mul]
      _ = -((uPlus * M first) * uPlus) := by
        rw [mul_assoc, hr, mul_neg, ← mul_assoc, hPlusSquare, one_mul, neg_neg]
  have hConjB : bPrime * b * bPrime⁻¹ = (zDual : H) ^ (c % 2) * b := by
    apply conjugate_of_move cliff hCliff
    rw [hPrime, map_mul, map_pow, hScalar]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · simp only [hc, pow_zero, one_mul]
      exact hJB
    · simp only [hc, pow_one]
      rw [mul_assoc, hJB, ← mul_assoc, hUB]
      simp only [neg_one_mul, neg_mul, one_mul, mul_assoc]
  have hFqPrime : Fq bPrime = bPrime := by
    apply hCliff
    rw [hIntertwine, hPrime, map_mul, map_pow, hFPlus, map_list_prod]
    have hm : (List.ofFn J).map Phi = List.ofFn J := by
      apply (List.map_congr_left (g := id) (by
        intro v hv; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv; exact hFJ j)).trans
      exact List.map_id _
    rw [hm]
  have hConjBar : hPrimeBar * piSC b * hPrimeBar⁻¹ = piSC b := by
    change piSC bPrime * piSC b * (piSC bPrime)⁻¹ = piSC b
    rw [← map_inv, ← map_mul, ← map_mul, hConjB, map_mul, map_pow, hPiScalar, one_pow, one_mul]
  have hCommute : Commute hPrimeBar (piSC b) := by
    change hPrimeBar * piSC b = piSC b * hPrimeBar
    calc
      _ = (hPrimeBar * piSC b * hPrimeBar⁻¹) * hPrimeBar := by group
      _ = _ := by rw [hConjBar]
  have hQ : FqBar hPrimeBar = hPrimeBar := by
    exact (hCoverSquare bPrime).symm.trans (congrArg piSC hFqPrime)
  have hK : kBar hPrimeBar = hPrimeBar := by
    change piSC b * hPrimeBar * (piSC b)⁻¹ = hPrimeBar
    rw [hCommute.eq.symm]
    group
  have hPower : ∀ n : ℕ, (kBar ^ n) hPrimeBar = hPrimeBar := by
    intro n
    induction n with
    | zero => rw [pow_zero, MulAut.one_apply]
    | succ n ih => rw [pow_succ, MulAut.mul_apply, hK, ih]
  have hF0 : F0Bar hPrimeBar = hPrimeBar := by
    change (kBar ^ (a * r)) (FqBar hPrimeBar) = hPrimeBar
    rw [hQ, hPower]
  have hF : F hPrimeBar = hPrimeBar := by
    rw [hActualF]
    change (kBar ^ x) (F0Bar hPrimeBar) = hPrimeBar
    rw [hF0, hPower]
  have hInvert : hPrimeBar * sDual * hPrimeBar⁻¹ = sDual⁻¹ := by
    rw [← hProjection]
    change piSC bPrime * piSC S * (piSC bPrime)⁻¹ = (piSC S)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, hConjS, map_mul, map_pow, hPiScalar,
      one_pow, one_mul, map_inv]
  exact ⟨hCommute, hF0, hF, hInvert⟩

end Feit.OddDOriginalY0RationalInverterR66
