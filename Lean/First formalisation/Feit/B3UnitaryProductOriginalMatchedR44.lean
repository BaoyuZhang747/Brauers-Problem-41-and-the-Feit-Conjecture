import Feit.B3UnitaryQuotientProductR44
import Feit.B3UnitaryFixedLowerR43

/-! The original CF4p/CF8p unitary lower branches, in the actual ambient.
The quotient carrier constructs the lower subgroup and line. Its field
fixedness gives the trivial extension on the prescribed complement, then
the retained R43 theorem pulls both unchanged representations through the
actual covering map. The covering square is tied to the SAME Spin quotient;
normal containment and surjectivity are derived from that square. No lower
carrier/line/matching/return witness is supplied. Upper-field and structural
source applicability remain explicit; whole unitary exhaustion is separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3UnitaryProductOriginalMatchedR44
open scoped MatrixGroups
open E6CyclicSubgroupR38 B3UnitaryQuotientProductR44

theorem exists_original_matched
    {F K N S A E : Type*} [Field F] [Field K] [Finite K]
    [Group N] [Group S] [Group A] [Finite A] [Group E] [Finite E]
    (j : SL(2, K) × SL(2, F) →* N) (pi : N →* S)
    (hpiSurj : Function.Surjective pi)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hpi : ∀ n, pi n = 1 ↔ n = 1 ∨ n = j (diagonalHom (-1), 1))
    (p B : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hK : Nat.card K = p ^ 2) (hB : B = 4 ∨ B = 8)
    (hresidue : B = 8 → p % 8 = 7)
    (phi : MulAut S)
    (hT : ∀ d : Kˣ, phi (quotientCarrier j pi (d, 1)) = quotientCarrier j pi (d, 1))
    (hU : phi (quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F))) =
      quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F)))
    (hnoncomm : ¬ IsMulCommutative S)
    (S0 : Subgroup A) [S0.Normal] (e : S ≃* S0) (g : A)
    (hcomp : S0.IsComplement' (Subgroup.zpowers g))
    (haction : ∀ s : S, (e (phi s) : A) = g * (e s : A) * g⁻¹)
    (hcentral : Subgroup.centralizer (S0 : Set A) = ⊥)
    (rho : OrdinaryIrreducibleCharacter S0)
    (X : CharacterExtensions S0 (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)
    (hXField : X.val.field ≤ cyclotomicField (B * p))
    (cover : E →* A) (L : Subgroup E) [L.Normal] (spin : N ≃* L)
    (hcover : ∀ n : N, cover (spin n : E) = (e (pi n) : A)) :
    ∃ u : S, orderOf u = B * p ∧
    ∃ M : Subgroup A, M = Subgroup.zpowers (e u : A) ∧ M < S0 ∧
    ∃ hLN : L ≤ S0.comap cover,
    ∃ hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S0 hLN),
    ∃ P : CyclotomicMatchedPairData L ((CyclicNormCarrier.carrier M g).comap cover)
      (rho.pullback (MatchedSurjectivePullback.normalMap cover L S0 hLN) hsurj)
      (conjugationImage L),
      P.alpha.field = cyclotomicField (B * p) ∧
      P.upperDimension = r ∧ HEq P.upper (R.comp cover) ∧ P.lowerDimension = 1 := by
  classical
  obtain ⟨d, hd, u, hu, horder, hproper, hfixed, betaS, hbetaS, hfieldS⟩ :=
    exists_original_lower j pi hker hpi p B hp hodd hK hB hresidue phi hT hU hnoncomm
  let inc : S →* A := S0.subtype.comp e.toMonoidHom
  have hinj : Function.Injective inc := Subtype.val_injective.comp e.injective
  have hrange : inc.range = S0 := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact (e s).property
    · intro hx
      refine ⟨e.symm ⟨x,hx⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  let M : Subgroup A := Subgroup.zpowers (inc u)
  have hMN : M ≤ S0 := Subgroup.zpowers_le.mpr (e u).property
  have hproperA : M < S0 := by
    have h := (Subgroup.map_lt_map_iff_of_injective (f := inc) hinj).mpr hproper
    rw [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, hrange] at h
    exact h
  have hufixed : phi u = u := hfixed ⟨u, Subgroup.mem_zpowers u⟩
  have hgu : Commute g (inc u) := by
    change g * (e u : A) = (e u : A) * g
    calc
      _ = (g * (e u : A) * g⁻¹) * g := by group
      _ = (e (phi u) : A) * g := by rw [haction]
      _ = (e u : A) * g := by rw [hufixed]
  have hfix : g ∈ Subgroup.centralizer (M : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact (hgu.zpow_right k).symm.eq
  have horderA : orderOf (inc u) = B * p :=
    (orderOf_injective inc hinj u).trans horder
  have hBpos : 0 < B := by rcases hB with rfl | rfl <;> decide
  obtain ⟨beta, hbeta, hfield⟩ := prescribed_line (inc u) (B * p)
    (Nat.mul_pos hBpos hp.pos) horderA
  have hXF : X.val.field ≤ characterField (fun x => (beta x : ℂ)) := by
    rw [hfield]
    exact hXField
  have hLN : L ≤ S0.comap cover := by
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
    rw [hcover, hn, e.apply_symm_apply]
  obtain ⟨P,hP,hr,hmodel,hlower⟩ :=
    B3UnitaryFixedLowerR43.exists_original_pullback S0 M g hcomp hMN hfix beta
      rho X R hR hXF hproperA hcentral cover L hLN hsurj
  exact ⟨u,horder,M,rfl,hproperA,hLN,hsurj,P,hP.trans hfield,hr,hmodel,hlower⟩

end Feit.B3UnitaryProductOriginalMatchedR44
