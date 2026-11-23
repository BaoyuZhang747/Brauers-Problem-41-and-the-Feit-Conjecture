import Feit.E8NonsplitOriginalInductionR51
import Feit.E8NonsplitOriginalLeviFieldR51

/-! Original nonsplit rank-one conclusion for either constituent of each
canonical Levi character. Each label has its OWN positive exponent a_i.
Actual inflation, full carrier invariance, normal induction and the upper
character transport are constructed before the retained rank-one theorem.
No upper invariance, selected extension or common return is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalRankOneCallerR51
open CyclicAutomorphismAmbient E8NonsplitOriginalLeviFieldR51
open E8NonsplitOriginalCarrierR51 E8NonsplitOriginalInductionR51
open E6TwistedTwoCommonReturnR45 CoprimeMultiplicitySourceGeometryR2

variable {S C I : Type} [Group S] [Fintype S] [Group C]
  (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (phi : MulAut S) (hP : P.map phi.toMonoidHom = P)
  (hL : L.map phi.toMonoidHom = L) (hU : U.map phi.toMonoidHom = U)
  (canonical : I → Irr L) (unipotent : I → Irr C)
  (hUnipotent : Function.Injective unipotent) (fieldLabel : Equiv.Perm I)
  (fieldC : MulAut C)
  (htransport : ∀ i x, unipotent (fieldLabel i) x = unipotent i (fieldC x))
  (hfixed : ∀ i x, unipotent i (fieldC x) = unipotent i x)
  (hcanonical : ∀ i l, canonical i l = canonical (fieldLabel i)
    ((CoinducedAutomorphismTransportR13.subgroupEquiv phi L L hL).symm l))

local notation "N" => normal phi
local notation "H" => CyclicLiftQuotientR14.carrier phi P 1

include hLP hUP hdis hfactor hP hL hU hUnipotent htransport hfixed hcanonical in
theorem original_rank_one_constituent
    (hproper : P < ⊤)
    (hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action phi))
    (chi0 chi1 : I → Irr S) (q : ℕ) (hq : 1 < q) (a : I → ℕ)
    (ha : ∀ i, 0 < a i)
    (hdegree : ∀ i, (chi1 i).degree = q ^ a i * (chi0 i).degree)
    (hInd : ∀ i, inducedCharacterFunction P
      (inflated P L U hLP hUP hdis hfactor (canonical i) : P → ℂ) =
        fun s => chi0 i s + chi1 i s)
    (hA : BrauerRealisationInput (Ambient phi)) (hN : BrauerRealisationInput N)
    (hH : BrauerRealisationInput H) (i : I) (b : Bool) :
    ∃ R : CyclotomicMatchedPairRealization S (branch (chi0 i) (chi1 i) b).realization
        (branch (chi0 i) (chi1 i) b).realization.automorphismStabilizer,
      R.ambient = Ambient phi ∧ HEq R.normal N ∧ HEq R.lower H ∧
      (R.lower.subgroupOf R.normal).map R.normalEquiv.toMonoidHom = P ∧
      HEq R.pair.alpha
        ((lowerCharacter phi P hP (inflated P L U hLP hUP hdis hfactor (canonical i))).realization.pullbackOfEquiv (intersectionEquiv N H).symm) ∧
      R.pair.alpha.field = (canonical i).field ∧
      (branch (chi0 i) (chi1 i) b).field ≤ (canonical i).field := by
  let rho := inflated P L U hLP hUP hdis hfactor (canonical i)
  let theta := lowerCharacter phi P hP rho
  let x0 := upperCharacter phi (chi0 i)
  let x1 := upperCharacter phi (chi1 i)
  let chi := branch x0 x1 b
  have hinv : ∀ y : H, ∀ m : (N).subgroupOf H,
      theta (conjugationAction ((N).subgroupOf H) y m) = theta m :=
    original_lower_invariance phi P hP rho
      (original_inflated_field_fixed P L U hLP hUP hdis hfactor phi hP hL hU
        canonical unipotent hUnipotent fieldLabel fieldC htransport hfixed hcanonical i)
  have hdeg : x1.degree = q ^ a i * x0.degree := by
    simp only [x0, x1, original_upper_degree]
    exact hdegree i
  have htrace (n : N) : chi n =
      (branch (chi0 i) (chi1 i) b).realization.character ((normalEquiv phi).symm n) := by
    cases b <;> simp only [chi, branch, Bool.false_eq_true, if_false, if_true,
      x0, x1, original_upper_values, Irr.realization_character]
  obtain ⟨j, R, hamb, hn, hh, hp, halpha, hfield, hupper⟩ :=
    E8RankOneOriginalFullActorR48.original_series_full_actor phi P hP hproper hfaithful hfull
      (fun _ : Unit => theta) (fun _ : Unit => x0) (fun _ : Unit => x1)
      (fun _ => hinv) (q ^ a i) (one_lt_pow' hq (ha i).ne') (fun _ => hdeg)
      (fun _ => original_two_constituents phi P hP rho (chi0 i) (chi1 i) (hInd i))
      {chi} (by intro x hx; exact ⟨(), b, Set.mem_singleton_iff.mp hx⟩)
      hA hN hH chi (Set.mem_singleton chi) (branch (chi0 i) (chi1 i) b).realization htrace
  have htheta : theta.field = (canonical i).field :=
    (original_lower_field phi P hP rho).trans
      (original_inflated_field P L U hLP hUP hdis hfactor (canonical i))
  refine ⟨R, hamb, hn, hh, hp, halpha, hfield.trans htheta, ?_⟩
  have hreal : (branch (chi0 i) (chi1 i) b).realization.field =
      (branch (chi0 i) (chi1 i) b).field := by
    change characterField (branch (chi0 i) (chi1 i) b).realization.character = _
    rw [Irr.realization_character]
    rfl
  rw [hreal, htheta] at hupper
  exact hupper

end Feit.E8NonsplitOriginalRankOneCallerR51
