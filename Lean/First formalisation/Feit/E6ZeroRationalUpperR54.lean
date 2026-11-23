import Feit.SourceAbelianTwoTheoremR2
import Feit.E7RationalSeriesBasicSetR44

/-! Original ZERO EZ5 rational upper application. The actual external action
permutes the complete rational series, and the same invariant rho fixes its
label. Exact support transport then constructs the stable block basic set
from the CE integral identity. The retained R2 theorem chooses one real alpha
and an extension of that SAME alpha, with both bounds on that SAME X.
Original series geometry, rho rationality/invariance and precise CS/cyclic
extendibility remain internal applicability inputs. No new torsor theory or
upper field/matched-pair conclusion is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroRationalUpperR54
open NumberField OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter
open AbelianTwoSemidirectGeometry

section BasicSet
variable {N H : Type} [Group N] [Finite N] [Group H]
  {ell : ℕ} [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell)
  (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The literal blocks meeting the actual ordinary series in one fixed
global residue convention and one fixed coefficient field. -/
def seriesBlocks (B : Set (Irr N)) : Set (ModularBlocks.Block C.field N) :=
  {b | ∃ psi ∈ B, C.OrdinarySupportedAt F b psi}

/-- Only the precise CE integral-basis identity, with no stability outcome. -/
def CEBasis (B : Set (Irr N)) : Prop :=
  IsBasisOfLattice
    (fun i : Selected B => fun n : PrimeRegularElement (G := N) ell =>
      selectedCharacter i n.val)
    (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
      (C.primeRegularRootLift N) (seriesBlocks C F B) => psi.val.val)

/-- The exact external-action form of the retained series/support argument.
The entire series and its actual blocks are stable because this rho is fixed. -/
theorem stable_basic_set (a : H →* MulAut N)
    {T : Type} (series : T → Set (Irr N))
    (hpartition : ∀ s t (chi : Irr N), chi ∈ series s → chi ∈ series t → s = t)
    (perm : H → T → T)
    (hperm : ∀ h t chi, chi ∈ series t →
      Irr.automorphism (a h) chi ∈ series (perm h t))
    (s : T) (rho : Irr N) (hocc : rho ∈ series s)
    (hinv : ∀ h n, rho (a h n) = rho n)
    (hSerre : C.SerreLatticeIndependenceInput)
    (hCE : CEBasis C F (series s)) : C.HasStableBlockBasicSet a rho := by
  have hparam (h : H) : perm h s = s := by
    have he := hperm h s rho hocc
    rw [(Irr.automorphism_eq_self_iff _ rho).mpr (hinv h)] at he
    exact hpartition (perm h s) s rho he hocc
  have hstable : IsStable a (series s) := by
    intro h chi hchi
    have he := hperm h s chi hchi
    rwa [hparam h] at he
  refine ⟨series s, seriesBlocks C F (series s), hstable, hocc, ?_, hCE⟩
  intro h b hb
  obtain ⟨psi, hpsi, hs⟩ := hb
  refine ⟨Irr.automorphism (a h) psi, hstable h psi hpsi, ?_⟩
  have ht := (C.ordinarySupportedAt_groupEquiv_iff F hSerre (a h) b psi).mpr hs
  have he : VirtualFiberProduct.pullbackIrr (a h).symm psi =
      Irr.automorphism (a h) psi := by
    apply Irr.ext
    intro n
    rw [VirtualFiberProduct.pullbackIrr_apply, Irr.automorphism_apply]
  rw [he] at ht
  exact ht
end BasicSet

/-- Choose the unique real odd-middle extension and one extension of it,
using the SAME rational rho and precise full-series CE inputs. All returned
field and involution bounds concern this single chosen X. -/
theorem exists_same_upper
    {N O P : Type} [Group N] [Group O] [Group P]
    [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
    (phi : O × P →* MulAut N) (rho : Irr N)
    (hExtendible : Nonempty (CharacterExtensions (normalN phi) (bottomCharacter phi rho)))
    (hO : Odd (Nat.card O)) (hP : IsPGroup 2 P)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normalN phi))
    (hL : BrauerRealisationInput (middleL phi))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup phi t))
    (hrational : rho.field = ⊥)
    (hinv : ∀ e : O × P, ∀ n : N, rho (phi e n) = rho n)
    {T : Type} (series : T → Set (Irr N)) (s : T) (hocc : rho ∈ series s)
    (hpartition : ∀ s t (chi : Irr N), chi ∈ series s → chi ∈ series t → s = t)
    (perm : O × P → T → T)
    (hperm : ∀ e t chi, chi ∈ series t →
      Irr.automorphism (phi e) chi ∈ series (perm e t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (r : ℕ) (hr : 0 < r)
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).NavarroStableTraceInput (normalN phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (C ell hell) Fbasis (series s)) :
    ∃ alpha : Irr (N ⋊[oddAction phi] O),
      (∀ x, star (alpha x) = alpha x) ∧
      ∃ halpha : ∀ n : N, alpha (SemidirectProduct.inl n) = rho n,
        (∀ beta : Irr (N ⋊[oddAction phi] O), (∀ x, star (beta x) = beta x) →
          (∀ n : N, beta (SemidirectProduct.inl n) = rho n) → beta = alpha) ∧
        ∃ X : CharacterExtensions (middleL phi) (middleCharacter phi alpha),
          X.val.field ≤ cyclotomicField (4 * Nat.card P * r) ∧
          X.val.conductor ∣ 4 * Nat.card P * r ∧
          ∀ t : O × P, orderOf t = 2 →
            (literalInvolutionRestriction phi rho
              (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho alpha X halpha) t).field ≤
                cyclotomicField (8 * r) := by
  have hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).HasStableBlockBasicSet (twoAction phi) rho := by
    intro ell hell htwo hnr
    letI : Fact ell.Prime := ⟨hell⟩
    exact stable_basic_set (C ell hell) Fbasis (twoAction phi) series hpartition
      (fun p => perm (1, p)) (fun p t chi hchi => hperm (1, p) t chi hchi)
      s rho hocc (fun p n => hinv (1, p) n) (hSerre ell hell) (hCE ell hell htwo hnr)
  obtain ⟨alpha, hreal, halpha, hext, huniq, hall⟩ :=
    SourceAbelianTwoTheoremR2.source_exists_and_all_extensions phi rho
      hExtendible hO hP hA hN hL hI hrational hinv C hSerre hNavarro hr hsets
  obtain ⟨X⟩ := hext
  exact ⟨alpha, hreal, halpha, huniq, X, (hall X).2⟩

end Feit.E6ZeroRationalUpperR54
