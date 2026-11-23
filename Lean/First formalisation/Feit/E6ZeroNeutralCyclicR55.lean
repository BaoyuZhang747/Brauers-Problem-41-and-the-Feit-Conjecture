import Feit.E6ZeroTransportedCyclicLineR55

/-! The neutral E6 cyclic subgroup uses the actual two-factor map in odd
characteristic, or the actual commuting order-eight/order-three elements
in characteristic two. No faithful central character or centre-separation
premise is used. The positive Lang law is applied inside the SAME B. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralCyclicR55
open scoped MatrixGroups

/-- The literal odd-characteristic diagonal/unipotent image has order 24p.
Containment in the actual B supplies graph fixedness; the image is already
prime-field fixed. Its line is constructed with the prescribed root. -/
theorem odd_generator_line
    {K L N X : Type*} [Field K] [Field L] [Finite K] [Group N] [Group X]
    (p : ℕ) [CharP L p] (hp : p.Prime) (hodd : Odd p) (hp5 : 5 ≤ p)
    (hK : Nat.card K = p ^ 2)
    (i : N →* X) (F tau : X →* X) (B : Subgroup X)
    (hgraphB : ∀ x ∈ B, tau x = x)
    (j : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x)) :
    ∃ d : Kˣ, orderOf d = 24 ∧ ∃ a0 : N,
      a0 = j (E6CyclicSubgroupR38.diagonalHom d,
        SL2BruhatCoordinatesR19.upper (1 : L)) ∧
      i a0 ∈ B ∧ F (i a0) = i a0 ∧ tau (i a0) = i a0 ∧
      orderOf a0 = 24 * p ∧ ∃ lambda0 : Subgroup.zpowers a0 →* ℂˣ,
      lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
        CyclicComplexPairingR3.complexRoot (24 * p) ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField (24 * p) := by
  obtain ⟨d,hd,a0,ha,ho,lambda0,hvalue,hfield⟩ :=
    E6CyclicSubgroupR38.exists_original_generator p 24 hp hodd hK
      (Or.inr ⟨hp5,Or.inr rfl⟩) j hker
  have haB : i a0 ∈ B := by rw [ha]; exact hjB _
  have hFa : F (i a0) = i a0 := by rw [ha]; exact hFj _
  exact ⟨d,hd,a0,ha,haB,hFa,hgraphB _ haB,ho,lambda0,hvalue,hfield⟩

/-- Use the SAME already-conjugated commuting elements. Their actual
orders eight and three give order 24 without any central-faithfulness
assumption or replacement of the original subgroup by an abstract one. -/
theorem two_generator_line
    {N X : Type*} [Group N] [Group X]
    (i : N →* X) (F tau : X →* X) (B : Subgroup X)
    (hgraphB : ∀ x ∈ B, tau x = x)
    (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t) :
    i (u * t) ∈ B ∧ F (i (u * t)) = i (u * t) ∧
      tau (i (u * t)) = i (u * t) ∧ orderOf (u * t) = 24 ∧
      ∃ lambda0 : Subgroup.zpowers (u * t) →* ℂˣ,
      lambda0 ⟨u * t, Subgroup.mem_zpowers (u * t)⟩ =
        CyclicComplexPairingR3.complexRoot 24 ∧
      characterField (fun x => (lambda0 x : ℂ)) = cyclotomicField 24 := by
  have haB : i (u * t) ∈ B := by rw [map_mul]; exact B.mul_mem huB htB
  have hFa : F (i (u * t)) = i (u * t) := by
    simp only [map_mul,hFu,hFt]
  obtain ⟨ho,lambda0,hvalue,hfield⟩ :=
    E6CyclicSubgroupR38.eight_three_generator_line u t hu ht hcomm
  exact ⟨haB,hFa,hgraphB _ haB,ho,lambda0,hvalue,hfield⟩

/-- Apply the actual positive Lang law on B to the inverse of the SAME
selected power. The original prescribed line is transported by this one
witness, and every corresponding value is retained. The exponent k is
kappa*m*j in the phase application: kappa=1 in characteristic two, and
kappa=p in odd characteristic. The right coordinate phi^f stays literal. -/
theorem same_B_lang_line
    {N X Q : Type*} [Group N] [Group X] [Group Q]
    (F tau : X →* X) (action : Q →* MulAut N)
    (i : N →* X) (hi : Function.Injective i) (phi gamma : Q)
    (hcompat : ∀ n, i (action phi n) = F (i n))
    (hgraph : ∀ n, i (action gamma n) = tau (i n))
    (houter : Commute phi gamma) (f : ℕ)
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup X) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (a0 : N) (haB : i a0 ∈ B) (hFa : F (i a0) = i a0)
    (k n : ℕ) (hn : 0 < n) (horder : orderOf a0 = n)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot n) :
    ∃ b ∈ B, b⁻¹ * F^[f] b = (i (a0 ^ k))⁻¹ ∧
      ∃ a g : N,
      i a = b * i a0 * b⁻¹ ∧ i g = LangNormCarrier.lift F b ∧
      orderOf a = orderOf a0 ∧ action gamma a = a ∧ action gamma g = g ∧
      (let h : N ⋊[action] Q := ⟨g,phi⟩
       h ^ f = SemidirectProduct.inl (a ^ k) * SemidirectProduct.inr (phi ^ f) ∧
       Commute h (SemidirectProduct.inl a) ∧
       Commute h (SemidirectProduct.inr gamma)) ∧
      ∃ lambda : Subgroup.zpowers a →* ℂˣ,
        lambda ⟨a, Subgroup.mem_zpowers a⟩ = CyclicComplexPairingR3.complexRoot n ∧
        characterField (fun x => (lambda x : ℂ)) = cyclotomicField n ∧
        ∀ (x0 : Subgroup.zpowers a0) (x : Subgroup.zpowers a),
          i (x : N) = b * i (x0 : N) * b⁻¹ → lambda x = lambda0 x0 := by
  have hcB : (i (a0 ^ k))⁻¹ ∈ B := by
    rw [map_pow]
    exact B.inv_mem (B.pow_mem haB k)
  obtain ⟨b,hb,hLang⟩ := hLangB _ hcB
  refine ⟨b,hb,hLang,?_⟩
  exact E6ZeroTransportedCyclicLineR55.exists_same_witness_line
    F tau action i hi phi gamma hcompat hgraph houter f hfixed
    a0 hFa (hgraphB _ haB) k b hLang (hgraphB _ hb) htF
    n hn horder lambda0 hvalue0

end Feit.E6ZeroNeutralCyclicR55
