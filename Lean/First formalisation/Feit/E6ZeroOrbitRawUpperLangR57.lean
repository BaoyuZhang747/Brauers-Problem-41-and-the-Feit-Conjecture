import Feit.E6ZeroRawCoordinateLangPowerR56
import Feit.E6ZeroOrbitCanonicalReturnR57

/-! Original length-three-orbit neutral E6 raw construction.
CE on the actual simply connected N selects alpha/X. Its precise quotient
upper is used throughout on the simple group D (the manuscript's S).
Derived rational middle and graph values kill that upper's canonical return
before selecting s. Each retained raw constructor is then used once for the
SAME s,b,a,g,lambda and nontrivial c or c*graph power. No fixed-branch cover
extension rho, independent return predicate or second upper is supplied.
Actual original models, quotient traces, series and later actor population
remain internal. Characteristic two uses phase kappa=1, not p=2.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitRawUpperLangR57
open scoped MatrixGroups
open AbelianTwoSemidirectGeometry E6ZeroOrbitUpperDescentR57
open E6ZeroOrbitCanonicalReturnR57

variable {N D O P : Type} [Group N] [Group D] [Group O] [Group P]
  [Finite N] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (phi : O × P →* MulAut N) (action : O × P →* MulAut D)
  (q : N →* D) (hq : Function.Surjective q)
  (hqaction : ∀ e, q.comp (phi e).toMonoidHom = (action e).toMonoidHom.comp q)
  (chi : Irr N) (rho : Irr D) (htrace : ∀ n, rho (q n) = chi n)
  (hrational : chi.field = ⊥)
  (alpha : Irr (N ⋊[oddAction phi] O))
  (halpha : ∀ n, alpha (SemidirectProduct.inl n) = chi n)
  (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
  (upper : CharacterExtensions (normalN action) (bottomCharacter action rho))
  (hvalues : ∀ a, upper.val (ambientQuotient phi action q hqaction a) = X.val a)

include phi hqaction alpha halpha X hvalues in
/-- SAME original length-three-orbit odd split neutral line and Lang lift. -/
theorem odd_split_from_original_orbit
    {K L Z : Type*} [Field K] [Field L] [Finite K] [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m p : ℕ) [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* D)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x)) :
    ∃ d : Kˣ, orderOf d = 24 ∧ ∃ a0 : D,
      a0 = j (E6CyclicSubgroupR38.diagonalHom d,
        SL2BruhatCoordinatesR19.upper (1 : L)) ∧
      orderOf a0 = 24 * p ∧ ∃ lambda0 : Subgroup.zpowers a0 →* ℂˣ,
      lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField (24 * p) ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine (normalN action) (bottomCharacter action rho) upper (cyclotomicField (24 * p))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * p))) hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' (normalN action) (SemidirectProduct.inr field)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i (a0 ^ (p * (m * s.val))))⁻¹ ∧
      ∃ a g : D,
        i a = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf a0 ∧ action graph a = a ∧ action graph g = g ∧
        (let h : D ⋊[action] (O × P) := ⟨g,field⟩
         h ^ f = SemidirectProduct.inl ((a ^ p) ^ (m * s.val)) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr graph)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ p) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
            i (x : D) = b * i (x0 : D) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ p) ^ (m * s.val)) := by
  have hmvalues := E6ZeroOrbitCanonicalReturnR57.middle_values_mem
    phi action q hqaction hq chi hrational alpha halpha X upper.val hvalues
    hreal hO hL (cyclotomicField (24 * p))
  have hmret := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup
    (normalN action) (bottomCharacter action rho) upper (cyclotomicField (24 * p)) ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
    (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * p))) hA (middleL action) (normalN_le_middleL action) hmvalues (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
  have hkill (b : middleL action) :
      CyclicNormExtensionReturns.returnLine (normalN action) (bottomCharacter action rho)
        upper (cyclotomicField (24 * p)) ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e)) (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * p))) hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' (normalN action) (b : Ambient action)) = 1 := by
    exact DFunLike.congr_fun hmret
      (QuotientGroup.mk' ((normalN action).subgroupOf (middleL action)) b)
  exact E6ZeroRawCoordinateLangPowerR56.odd_split_from_raw_coordinates (K := K) (L := L)
    F tau action i hi field graph hcompat hgraph houter f e m p hp hp5 hK hf hk hcop
    coords hfieldCoord
    (normalN action) (bottomCharacter action rho)
    upper
    (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * p))) hA (middleL action) hkill
    hpower hfixed B hgraphB hLangB htF
    j hker hjB hFj


include phi hqaction alpha halpha X hvalues in
/-- SAME original length-three-orbit odd twisted neutral line and Lang lift. -/
theorem odd_twisted_from_original_orbit
    {K L Z : Type*} [Field K] [Field L] [Finite K] [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m p : ℕ) [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (coords : (O × P) ≃* Multiplicative (ZMod (2 * f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hgraphCoord : coords graph = Multiplicative.ofAdd (f : ZMod (2 * f)))
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hm : Odd m)
    (hgraphField : characterField (fun x : involutionGroup action graph =>
      upper.val (x : Ambient action)) ≤ (cyclotomicField (24 * p)))
    (hmiddle : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 * 2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* D)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x)) :
    ∃ d : Kˣ, orderOf d = 24 ∧ ∃ a0 : D,
      a0 = j (E6CyclicSubgroupR38.diagonalHom d,
        SL2BruhatCoordinatesR19.upper (1 : L)) ∧
      orderOf a0 = 24 * p ∧ ∃ lambda0 : Subgroup.zpowers a0 →* ℂˣ,
      lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField (24 * p) ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine (normalN action) (bottomCharacter action rho) upper (cyclotomicField (24 * p))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * p))) hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
        (QuotientGroup.mk' (normalN action) (SemidirectProduct.inr field)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i (a0 ^ (p * (m * s.val))))⁻¹ ∧
      ∃ a g : D,
        i a = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf a0 ∧ action graph a = a ∧ action graph g = g ∧
        (let h : D ⋊[action] (O × P) := ⟨g,field⟩
         h ^ f = SemidirectProduct.inl ((a ^ p) ^ (m * s.val)) *
           SemidirectProduct.inr graph ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr graph)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * p) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ p) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
            i (x : D) = b * i (x0 : D) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * p) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ p) ^ (m * s.val)) := by
  obtain ⟨hkill,hg⟩ := E6ZeroOrbitCanonicalReturnR57.canonical_returns
    phi action q hqaction hq chi rho htrace hrational alpha halpha X upper hvalues
    hreal hO hL (cyclotomicField (24 * p)) ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e)) hA graph hgraphField (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) hk hcop)
  have hgraphReturn := hg ⟨SemidirectProduct.inr graph, by
    change graph ∈ Subgroup.zpowers graph
    exact Subgroup.mem_zpowers graph⟩
  exact E6ZeroRawCoordinateLangPowerR56.odd_twisted_from_raw_coordinates (K := K) (L := L)
    F tau action i hi field graph hcompat hgraph houter f e m p hp hp5 hK hf hk hcop
    coords hfieldCoord hgraphCoord
    (normalN action) (bottomCharacter action rho)
    upper
    (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * p))) hA (middleL action) hkill
    hm hgraphReturn hmiddle hfixed B hgraphB hLangB htF
    j hker hjB hFj


include phi hqaction alpha halpha X hvalues in
/-- SAME original length-three-orbit two split neutral line and Lang lift. -/
theorem two_split_from_original_orbit
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ)
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t) :
    orderOf (u * t) = 24 ∧ ∃ lambda0 : Subgroup.zpowers (u * t) →* ℂˣ,
      lambda0 ⟨u * t, Subgroup.mem_zpowers (u * t)⟩ = CyclicComplexPairingR3.complexRoot 24 ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField 24 ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine (normalN action) (bottomCharacter action rho) upper (cyclotomicField (24 * 1))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * 1))) hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' (normalN action) (SemidirectProduct.inr field)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1)).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i ((u * t) ^ (1 * (m * s.val))))⁻¹ ∧
      ∃ a g : D,
        i a = b * i (u * t) * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf (u * t) ∧ action graph a = a ∧ action graph g = g ∧
        (let h : D ⋊[action] (O × P) := ⟨g,field⟩
         h ^ f = SemidirectProduct.inl ((a ^ 1) ^ (m * s.val)) ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr graph)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * 1) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ 1) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers (u * t)) (x : Subgroup.zpowers a),
            i (x : D) = b * i (x0 : D) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ 1) ^ (m * s.val)) := by
  have hmvalues := E6ZeroOrbitCanonicalReturnR57.middle_values_mem
    phi action q hqaction hq chi hrational alpha halpha X upper.val hvalues
    hreal hO hL (cyclotomicField (24 * 1))
  have hmret := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup
    (normalN action) (bottomCharacter action rho) upper (cyclotomicField (24 * 1)) ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
    (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * 1))) hA (middleL action) (normalN_le_middleL action) hmvalues (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
  have hkill (b : middleL action) :
      CyclicNormExtensionReturns.returnLine (normalN action) (bottomCharacter action rho)
        upper (cyclotomicField (24 * 1)) ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e)) (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * 1))) hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' (normalN action) (b : Ambient action)) = 1 := by
    exact DFunLike.congr_fun hmret
      (QuotientGroup.mk' ((normalN action).subgroupOf (middleL action)) b)
  exact E6ZeroRawCoordinateLangPowerR56.two_split_from_raw_coordinates
    F tau action i hi field graph hcompat hgraph houter f e m hf
    coords hfieldCoord
    (normalN action) (bottomCharacter action rho)
    upper
    (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * 1))) hA (middleL action) hkill
    hpower hfixed B hgraphB hLangB htF
    u t hu ht hcomm huB htB hFu hFt


include phi hqaction alpha halpha X hvalues in
/-- SAME original length-three-orbit two twisted neutral line and Lang lift. -/
theorem two_twisted_from_original_orbit
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ)
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod (2 * f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hgraphCoord : coords graph = Multiplicative.ofAdd (f : ZMod (2 * f)))
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hm : Odd m)
    (hgraphField : characterField (fun x : involutionGroup action graph =>
      upper.val (x : Ambient action)) ≤ (cyclotomicField (24 * 1)))
    (hmiddle : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 * 2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t) :
    orderOf (u * t) = 24 ∧ ∃ lambda0 : Subgroup.zpowers (u * t) →* ℂˣ,
      lambda0 ⟨u * t, Subgroup.mem_zpowers (u * t)⟩ = CyclicComplexPairingR3.complexRoot 24 ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField 24 ∧
    ∃ s : Fin (2 ^ e),
      CyclicNormExtensionReturns.returnLine (normalN action) (bottomCharacter action rho) upper (cyclotomicField (24 * 1))
        ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e))
        (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * 1))) hA (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
        (QuotientGroup.mk' (normalN action) (SemidirectProduct.inr field)) =
      CyclotomicKummerCocycle.complexRatio
        (E6ZeroNeutralPhaseCallersR55.standardPhase e s)
        (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1)).val ∧
      ∃ b ∈ B, b⁻¹ * F^[f] b = (i ((u * t) ^ (1 * (m * s.val))))⁻¹ ∧
      ∃ a g : D,
        i a = b * i (u * t) * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
        orderOf a = orderOf (u * t) ∧ action graph a = a ∧ action graph g = g ∧
        (let h : D ⋊[action] (O × P) := ⟨g,field⟩
         h ^ f = SemidirectProduct.inl ((a ^ 1) ^ (m * s.val)) *
           SemidirectProduct.inr graph ∧
         Commute h (SemidirectProduct.inl a) ∧ Commute h (SemidirectProduct.inr graph)) ∧
        ∃ lambda : Subgroup.zpowers a →* ℂˣ,
          lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot (24 * 1) ∧
          characterField (fun x => (lambda x : ℂ)) = cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ 1) ^ (m * s.val)) ∧
          (∀ (x0 : Subgroup.zpowers (u * t)) (x : Subgroup.zpowers a),
            i (x : D) = b * i (x0 : D) * b⁻¹ → lambda x = lambda0 x0) ∧
          characterField (fun x => (E6ZeroAmbientCyclicLineR55.line action a lambda x : ℂ)) =
            cyclotomicField (24 * 1) ∧
          (Units.map cyclotomicClosure.subtype.toMonoidHom
            (E6ZeroNeutralPhaseCallersR55.standardPhase e s)) ^ f =
            E6ZeroAmbientCyclicLineR55.line action a lambda
              ((E6ZeroAmbientCyclicLineR55.generator action a ^ 1) ^ (m * s.val)) := by
  obtain ⟨hkill,hg⟩ := E6ZeroOrbitCanonicalReturnR57.canonical_returns
    phi action q hqaction hq chi rho htrace hrational alpha halpha X upper hvalues
    hreal hO hL (cyclotomicField (24 * 1)) ((CyclicNormGeneratorLift.base_le e).trans (CyclicNormGeneratorLift.ambient_le e)) hA graph hgraphField (CyclicNormGeneratorLift.generator e (by decide : 4 ∣ 24) (by decide : Odd (1 : ℕ)) (by decide : Nat.Coprime 24 1))
  have hgraphReturn := hg ⟨SemidirectProduct.inr graph, by
    change graph ∈ Subgroup.zpowers graph
    exact Subgroup.mem_zpowers graph⟩
  exact E6ZeroRawCoordinateLangPowerR56.two_twisted_from_raw_coordinates
    F tau action i hi field graph hcompat hgraph houter f e m hf
    coords hfieldCoord hgraphCoord
    (normalN action) (bottomCharacter action rho)
    upper
    (rational_base_bound action q hq chi rho htrace hrational (cyclotomicField (24 * 1))) hA (middleL action) hkill
    hm hgraphReturn hmiddle hfixed B hgraphB hLangB htF
    u t hu ht hcomm huB htB hFu hFt

end Feit.E6ZeroOrbitRawUpperLangR57
