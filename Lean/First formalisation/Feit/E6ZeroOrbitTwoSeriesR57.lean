import Feit.E6ZeroOrbitTwoGeometryR57
import Feit.E6ZeroOrbitSplitUpperR57
import Feit.E6ZeroOrbitTwistedUpperR57

/-! Original length-three characteristic-two ZERO series application.
The precise neutral CE and ordinary-extension application on the actual simply connected N
selects ONE real alpha and ONE X, then descends that same X to the simple
quotient upper. Its simultaneous whole and graph field bounds feed the
same phase/Lang/line construction. No alpha, X, upper, field bound or lower
outcome is supplied. Actual series, models, geometry and cover remain internal.
The actual characteristic is 2 and the phase exponent is 1 on the same 8-times-3 line. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitTwoSeriesR57
open scoped MatrixGroups
open NumberField AbelianTwoSemidirectGeometry E6ZeroNeutralParameterOrderR56
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter
open E6ZeroOrbitUpperDescentR57

variable {N D O P Q : Type} [Group N] [Group D] [Group O] [Group P]
  [Group Q] [Finite Q] [Group.IsPerfect Q] [Finite N] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (phi : O × P →* MulAut N) (action : O × P →* MulAut D)
  (q : N →* D) (hq : Function.Surjective q)
  (hqaction : ∀ e, q.comp (phi e).toMonoidHom = (action e).toMonoidHom.comp q)
  (chi : Irr N) (rho : Irr D) (htrace : ∀ n, rho (q n) = chi n)
  (hrational : chi.field = ⊥)


include phi action q hq hqaction chi rho htrace hrational in
/-- One original neutral-series upper gives the phase-one prescribed cover pair. -/
theorem split_from_original_neutral_series
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t)
    (hgraphCoord : coords graph = (1, Multiplicative.ofAdd 1))
    (pi : Q →* D) (hpi : Function.Surjective pi)
    (hkerQ : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = rho (pi q))
    (jAut : Ambient action →* MulAut D) (hjAut : Function.Injective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl (jAut z x) =
      z * SemidirectProduct.inl x * z⁻¹)
    (delta : MulAut D) (labels : Fin 3 → Irr D)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ x, rho ((delta ^ (k : ℕ)) x) = labels k x)
    (hform : ∀ a : MulAut D, ∃ b : Ambient action, ∃ k : Fin 3,
      a = jAut b * delta ^ (k : ℕ))
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hnoncomm : ¬ IsMulCommutative (normalN action))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U)
    {U G Label : Type} [Group U] [Group G]
    (hCS2 : ∀ eta : Irr N,
      (∀ x : O × P, ∀ n : N, eta (phi x n) = eta n) →
        Nonempty (CharacterExtensions (normalN phi) (bottomCharacter phi eta)))
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e + 1))
    (hAN : BrauerRealisationInput (Ambient phi))
    (hNN : BrauerRealisationInput (normalN phi))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup phi t))
    (hinv : ∀ x : O × P, ∀ n : N, chi (phi x n) = chi n)
    (series : Label → Set (Irr N)) (label : Label) (hocc : chi ∈ series label)
    (hpartition : ∀ s t (chi : Irr N), chi ∈ series s → chi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ e t chi, chi ∈ series t →
      Irr.automorphism (phi e) chi ∈ series (perm e t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).NavarroStableTraceInput (normalN phi))
    (parameter : Label → G) (Fdual : G →* G)
    (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z)
    (hparameter : parameter label = s)
    (hsemisimple : semisimple s) (hfixedParameter : Fdual s = s)
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr N, ∃ d : ℕ,
      ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (C ell hell).field N))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (C ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr N, ∃ d : ℕ, ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := N) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((C ell hell).primeRegularRootLift N) (CEblocks ell hell t) => psi.val.val)) :
    ∃ R : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      R.pair.alpha.field = cyclotomicField (24 * 1) ∧ R.pair.alpha.degree = 1 := by
  obtain ⟨alpha, hreal, halpha, huniq, X, hXF, hXC, upper, hvalues,
    hfield, hconductor, hYF, hYC, hYG⟩ :=
    E6ZeroOrbitSplitUpperR57.from_original_neutral_series phi chi
      hCS2 hO hP hAN hNN hL hI hrational hinv series label hocc hpartition
      perm hperm Fbasis 1 (by decide : 0 < (1 : ℕ)) C hSerre hNavarro parameter Fdual semisimple
      Good hgoodE6 evaluate zeta3 zeta6 h3 h6 k b z s hz hz3 hs hparameter
      hsemisimple hfixedParameter 2 componentOrder (Or.inl rfl) hcomponent
      hmodels CEblocks hblocks hCEpublished action q hq hqaction rho htrace
  have hbound : 4 * Nat.card P * (3 * 1) = 24 * 2 ^ e * 1 := by
    rw [hcardP, pow_succ]
    ring
  have hgraphOrder : orderOf graph = 2 := by
    rw [← coords.orderOf_eq graph, hgraphCoord]
    change orderOf ((MonoidHom.inr (Multiplicative (ZMod f))
      (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1)) = 2
    rw [orderOf_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact ZMod.addOrderOf_one 2
  have hgraphBound : 8 * (3 * 1) = 24 * 1 := by ring
  rw [hbound] at hXF
  have hgraphField : characterField (fun x : involutionGroup phi graph =>
      X.val (x : Ambient phi)) ≤ cyclotomicField (8 * (3 * 1)) :=
    (graph_field_eq phi action q hqaction hq X.val upper.val hvalues graph).symm.le.trans
      (hYG graph hgraphOrder)
  rw [hgraphBound] at hgraphField
  exact E6ZeroOrbitTwoGeometryR57.split_from_original_geometry
    phi action q hq hqaction chi rho htrace hrational alpha halpha X upper hvalues
    F tau i hi field graph hcompat hgraph houter f e m hf coords hfieldCoord hreal
    hO hL hA hpower hfixed B hgraphB hLangB htF u t hu ht hcomm huB htB hFu hFt
    hgraphCoord pi hpi hkerQ chiQ hinflate jAut hjAut hconj delta labels hlabels hzero
    htransport hform lift hlift hnoncomm hXF hgraphField hSub hBB hBU


include phi action q hq hqaction chi rho htrace hrational in
/-- One original neutral-series upper gives the phase-one prescribed cover pair. -/
theorem twisted_from_original_neutral_series
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod (2 * f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hgraphCoord : coords graph = Multiplicative.ofAdd (f : ZMod (2 * f)))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hm : Odd m)
    (hmiddle : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 * 2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t)
    (pi : Q →* D) (hpi : Function.Surjective pi)
    (hkerQ : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = rho (pi q))
    (jAut : Ambient action →* MulAut D) (hjAut : Function.Injective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl (jAut z x) =
      z * SemidirectProduct.inl x * z⁻¹)
    (delta : MulAut D) (labels : Fin 3 → Irr D)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ x, rho ((delta ^ (k : ℕ)) x) = labels k x)
    (hform : ∀ a : MulAut D, ∃ b : Ambient action, ∃ k : Fin 3,
      a = jAut b * delta ^ (k : ℕ))
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hnoncomm : ¬ IsMulCommutative (normalN action))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U)
    {U G Label : Type} [Group U] [Group G]
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e + 1))
    (hAN : BrauerRealisationInput (Ambient phi))
    (hNN : BrauerRealisationInput (normalN phi))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup phi t))
    (hinv : ∀ x : O × P, ∀ n : N, chi (phi x n) = chi n)
    (series : Label → Set (Irr N)) (label : Label) (hocc : chi ∈ series label)
    (hpartition : ∀ s t (chi : Irr N), chi ∈ series s → chi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ e t chi, chi ∈ series t →
      Irr.automorphism (phi e) chi ∈ series (perm e t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).NavarroStableTraceInput (normalN phi))
    (parameter : Label → G) (Fdual : G →* G)
    (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z)
    (hparameter : parameter label = s)
    (hsemisimple : semisimple s) (hfixedParameter : Fdual s = s)
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr N, ∃ d : ℕ,
      ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (C ell hell).field N))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (C ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr N, ∃ d : ℕ, ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := N) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((C ell hell).primeRegularRootLift N) (CEblocks ell hell t) => psi.val.val)) :
    ∃ R : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      R.pair.alpha.field = cyclotomicField (24 * 1) ∧ R.pair.alpha.degree = 1 := by
  obtain ⟨alpha, hreal, halpha, huniq, X, hXF, hXC, upper, hvalues,
    hfield, hconductor, hYF, hYC, hYG⟩ :=
    E6ZeroOrbitTwistedUpperR57.from_original_neutral_series phi chi
      f coords hO hP hAN hNN hL hI hrational hinv series label hocc hpartition
      perm hperm Fbasis 1 (by decide : 0 < (1 : ℕ)) C hSerre hNavarro parameter Fdual semisimple
      Good hgoodE6 evaluate zeta3 zeta6 h3 h6 k b z s hz hz3 hs hparameter
      hsemisimple hfixedParameter 2 componentOrder (Or.inl rfl) hcomponent
      hmodels CEblocks hblocks hCEpublished action q hq hqaction rho htrace
  have hbound : 4 * Nat.card P * (3 * 1) = 24 * 2 ^ e * 1 := by
    rw [hcardP, pow_succ]
    ring
  have hgraphOrder : orderOf graph = 2 := by
    rw [← coords.orderOf_eq graph, hgraphCoord]
    change addOrderOf (f : ZMod (2 * f)) = 2
    rw [ZMod.addOrderOf_coe' (2 * f) (NeZero.ne f), Nat.gcd_mul_left_left,
      Nat.mul_div_left 2 (Nat.pos_of_ne_zero (NeZero.ne f))]
  have hgraphBound : 8 * (3 * 1) = 24 * 1 := by ring
  rw [hbound] at hXF
  have hgraphField : characterField (fun x : involutionGroup phi graph =>
      X.val (x : Ambient phi)) ≤ cyclotomicField (8 * (3 * 1)) :=
    (graph_field_eq phi action q hqaction hq X.val upper.val hvalues graph).symm.le.trans
      (hYG graph hgraphOrder)
  rw [hgraphBound] at hgraphField
  exact E6ZeroOrbitTwoGeometryR57.twisted_from_original_geometry
    phi action q hq hqaction chi rho htrace hrational alpha halpha X upper hvalues
    F tau i hi field graph hcompat hgraph houter f e m hf coords hfieldCoord hgraphCoord
    hreal hO hL hA hm hgraphField hmiddle hfixed B hgraphB hLangB htF
    u t hu ht hcomm huB htB hFu hFt pi hpi hkerQ chiQ hinflate jAut hjAut hconj
    delta labels hlabels hzero htransport hform lift hlift hnoncomm hXF hSub hBB hBU

end Feit.E6ZeroOrbitTwoSeriesR57
