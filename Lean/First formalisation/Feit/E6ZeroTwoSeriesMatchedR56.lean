import Feit.E6ZeroTwoOriginalGeometryR56
import Feit.E6ZeroRationalUpperR54

/-! Original characteristic-two split/twisted ZERO series-to-pair composition. The exact complete
rational series/CE inputs select ONE real alpha and ONE extension X. Its
simultaneous field bounds are specialized at r=3 and |P|=2^(e+1), then this
same X selects the phase before the original B/Lang/line construction.
No independent upper extension, upper field, graph field or lower outcome
is assumed. Actual rational rho, invariant full series, CS extendibility,
pinned geometry/cover/actor/source applicability remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroTwoSeriesMatchedR56
open scoped MatrixGroups
open NumberField AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55

variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (action : O × P →* MulAut D)
  (pi : Q →* S) (hpi : Function.Surjective pi)
  (hkerQ : pi.ker = Subgroup.center Q)
  (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
  (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hkerQ chi hcentral)))
  (hrational : rho.val.field = ⊥)

include S action pi hpi hkerQ chi hcentral rho hrational in
/-- One original series-selected extension feeds the same geometric matched pair. -/
theorem two_split_from_original_series
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t)
    (hgraphCoord : coords graph = (1,Multiplicative.ofAdd 1))
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hjAutSurj : Function.Surjective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl ((jAut z x : S) : D) =
      z * SemidirectProduct.inl (x : D) * z⁻¹)
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    {G : Type*} [Group G] (Fsc tauSc : G →* G) (piG : G →* Z)
    (hpiF : ∀ x, piG (Fsc x) = F (piG x)) (Bsc Tsc : Subgroup G)
    (hB : Bsc.map piG = B) (hFBsc : ∀ x ∈ Bsc, Fsc x ∈ Bsc)
    (htBsc : ∀ x ∈ Bsc, tauSc x = x)
    (hkerG : ∀ x, piG x = 1 → x ∈ Tsc)
    (hcube : ∀ x, piG x = 1 → x ^ 3 = 1)
    (h2primary : ∀ x, x ∈ Bsc → x ∈ Tsc → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.splitFixed Fsc f).map piG).comap i) = S)
    (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ 2)
    (hgraphDelta : ∀ d ∈ Delta, action graph d = d⁻¹)
    (hExtendible : Nonempty (CharacterExtensions (normalN action)
      (bottomCharacter action rho.val)))
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e+1))
    (hinv : ∀ x : O × P, ∀ n : D, rho.val (action x n) = rho.val n)
    {Label : Type} (series : Label → Set (Irr D)) (s0 : Label)
    (hocc : rho.val ∈ series s0)
    (hpartition : ∀ s t (psi : Irr D), psi ∈ series s → psi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ x t psi, psi ∈ series t →
      Irr.automorphism (action x) psi ∈ series (perm x t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).NavarroStableTraceInput (normalN action))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ (3*1) →
      letI : Fact ell.Prime := ⟨hell⟩
      E6ZeroRationalUpperR54.CEBasis (residue ell hell) Fbasis (series s0)) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*1) ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨alpha,hreal,halpha,huniq,X,hXE,hconductor,hgraphAll⟩ :=
    E6ZeroRationalUpperR54.exists_same_upper action rho.val hExtendible hO hP hA
      (hSub _) hL (fun t _ => hSub _) hrational hinv series s0 hocc hpartition perm hperm
      Fbasis (3*1) (by decide : 0 < 3*1) residue hSerre hNavarro hCE
  have hbound : 4 * Nat.card P * (3*1) = 24 * 2 ^ e * 1 := by
    rw [hcardP, pow_succ]
    ring
  have hgraphOrder : orderOf graph = 2 := by
    rw [← coords.orderOf_eq graph, hgraphCoord]
    change orderOf ((MonoidHom.inr (Multiplicative (ZMod f))
      (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1)) = 2
    rw [orderOf_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact ZMod.addOrderOf_one 2
  have hgraphBound : 8 * (3*1) = 24*1 := by ring
  rw [hbound] at hXE
  have hgraphField := hgraphAll graph hgraphOrder
  rw [hgraphBound] at hgraphField
  exact E6ZeroTwoOriginalGeometryR56.two_split_from_original_geometry S action pi hpi hkerQ
    chi hcentral rho hrational alpha halpha X F tau i hi field graph hcompat hgraph houter
    f e m hf coords hfieldCoord hreal hO hL hA hpower hfixed B hgraphB
    hLangB htF u t hu ht hcomm huB htB hFu hFt hgraphCoord jAut hjAut hjAutSurj hconj lift hlift hXE
    hgraphField hSub hBB hBU Fsc tauSc piG hpiF Bsc Tsc hB hFBsc htBsc hkerG hcube
    h2primary hSmodel Delta hcentralB hinter boundary torus connecting hkerS hnaturality
    honto hcard threeSylow hDelta hnoncomm hfieldDelta hgraphDelta


include S action pi hpi hkerQ chi hcentral rho hrational in
/-- One original series-selected extension feeds the same geometric matched pair. -/
theorem two_twisted_from_original_series
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod (2*f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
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
    (hgraphCoord : coords graph = Multiplicative.ofAdd (f : ZMod (2*f)))
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hjAutSurj : Function.Surjective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl ((jAut z x : S) : D) =
      z * SemidirectProduct.inl (x : D) * z⁻¹)
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    {G : Type*} [Group G] (Fsc tauSc : G →* G) (piG : G →* Z)
    (hpiF : ∀ x, piG (Fsc x) = F (piG x)) (Bsc Tsc : Subgroup G)
    (hB : Bsc.map piG = B) (hFBsc : ∀ x ∈ Bsc, Fsc x ∈ Bsc)
    (htBsc : ∀ x ∈ Bsc, tauSc x = x)
    (hkerG : ∀ x, piG x = 1 → x ∈ Tsc)
    (hcube : ∀ x, piG x = 1 → x ^ 3 = 1)
    (h2primary : ∀ x, x ∈ Bsc → x ∈ Tsc → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.twistedFixed Fsc tauSc f).map piG).comap i) = S)
    (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ 2)
    (hgraphDelta : ∀ d ∈ Delta, action graph d = d⁻¹)    (hExtendible : Nonempty (CharacterExtensions (normalN action)
      (bottomCharacter action rho.val)))
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e+1))
    (hinv : ∀ x : O × P, ∀ n : D, rho.val (action x n) = rho.val n)
    {Label : Type} (series : Label → Set (Irr D)) (s0 : Label)
    (hocc : rho.val ∈ series s0)
    (hpartition : ∀ s t (psi : Irr D), psi ∈ series s → psi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ x t psi, psi ∈ series t →
      Irr.automorphism (action x) psi ∈ series (perm x t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).NavarroStableTraceInput (normalN action))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ (3*1) →
      letI : Fact ell.Prime := ⟨hell⟩
      E6ZeroRationalUpperR54.CEBasis (residue ell hell) Fbasis (series s0)) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*1) ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨alpha,hreal,halpha,huniq,X,hXE,hconductor,hgraphAll⟩ :=
    E6ZeroRationalUpperR54.exists_same_upper action rho.val hExtendible hO hP hA
      (hSub _) hL (fun t _ => hSub _) hrational hinv series s0 hocc hpartition perm hperm
      Fbasis (3*1) (by decide : 0 < 3*1) residue hSerre hNavarro hCE
  have hbound : 4 * Nat.card P * (3*1) = 24 * 2 ^ e * 1 := by
    rw [hcardP, pow_succ]
    ring
  have hgraphOrder : orderOf graph = 2 := by
    rw [← coords.orderOf_eq graph, hgraphCoord]
    change addOrderOf (f : ZMod (2*f)) = 2
    rw [ZMod.addOrderOf_coe' (2*f) (NeZero.ne f), Nat.gcd_mul_left_left,
      Nat.mul_div_left 2 (Nat.pos_of_ne_zero (NeZero.ne f))]
  have hgraphBound : 8 * (3*1) = 24*1 := by ring
  rw [hbound] at hXE
  have hgraphField := hgraphAll graph hgraphOrder
  rw [hgraphBound] at hgraphField
  exact E6ZeroTwoOriginalGeometryR56.two_twisted_from_original_geometry S action pi hpi hkerQ
    chi hcentral rho hrational alpha halpha X F tau i hi field graph hcompat hgraph houter
    f e m hf coords hfieldCoord hreal hO hL hA hm hmiddle hfixed B
    hgraphB hLangB htF u t hu ht hcomm huB htB hFu hFt hgraphCoord jAut hjAut hjAutSurj hconj lift hlift hXE
    hgraphField hSub hBB hBU Fsc tauSc piG hpiF Bsc Tsc hB hFBsc htBsc hkerG hcube
    h2primary hSmodel Delta hcentralB hinter boundary torus connecting hkerS hnaturality
    honto hcard threeSylow hDelta hnoncomm hfieldDelta hgraphDelta

end Feit.E6ZeroTwoSeriesMatchedR56
