import Feit.CyclicLineCoordinates

/-! Literal scalar cosets and their exact scalar stabilizers.  The finite
intersection count is the scalar-side gcd calculation in the uniform
staircase argument.  No character-label, selftwist or constituent-field
identification is inferred from this elementary group calculation. -/

noncomputable section
namespace Feit.ScalarCosetStabilizerR3

section Cosets
variable {G : Type*} [CommGroup G]

def support (H : Subgroup G) (lam : G) : Set G := {x | lam⁻¹ * x ∈ H}

@[simp] theorem mem_support (H : Subgroup G) (lam x : G) :
    x ∈ support H lam ↔ lam⁻¹ * x ∈ H := Iff.rfl

@[simp] theorem self_mem_support (H : Subgroup G) (lam : G) :
    lam ∈ support H lam := by simp [support]

theorem support_eq_image (H : Subgroup G) (lam : G) :
    support H lam = (fun x => lam * x) '' (H : Set G) := by
  ext x
  constructor
  · intro hx
    exact ⟨lam⁻¹*x,hx,by simp⟩
  · rintro ⟨y,hy,rfl⟩
    simpa [support] using hy

theorem support_eq_iff (H : Subgroup G) (lam mu : G) :
    support H lam = support H mu ↔ lam⁻¹ * mu ∈ H := by
  constructor
  · intro h
    have hm := self_mem_support H mu
    rwa [← h] at hm
  · intro hm
    ext x
    constructor
    · intro hx
      have hh := H.mul_mem (H.inv_mem hm) hx
      simpa [support, mul_assoc] using hh
    · intro hx
      have hh := H.mul_mem hm hx
      simpa [support, mul_assoc] using hh

theorem scalar_stabilizer_iff (H : Subgroup G) (lam c : G) :
    support H (c*lam) = support H lam ↔ c ∈ H := by
  rw [support_eq_iff]
  simp [mul_comm]

theorem stabilizer_inside (H K : Subgroup G) (lam : G) :
    {c : G | c ∈ K ∧ support H (c*lam) = support H lam} =
      (K ⊓ H : Subgroup G) := by
  ext c
  simp [scalar_stabilizer_iff]

/-- Equality up to an actual scalar in K is equality in the actual
product subgroup. The witnesses remain actual scalars. -/
theorem translate_exists_iff (H K : Subgroup G) (lam mu : G) :
    (∃ c : K, support H (c.val*lam) = support H mu) ↔
      lam⁻¹*mu ∈ H ⊔ K := by
  constructor
  · rintro ⟨c,hc⟩
    rw [support_eq_iff] at hc
    have hm := Subgroup.mul_mem_sup hc c.property
    convert hm using 1 <;> simp [mul_comm, mul_left_comm, mul_assoc]
  · intro hm
    obtain ⟨y,hy,z,hz,hprod⟩ := Subgroup.mem_sup.mp hm
    refine ⟨⟨z,hz⟩, (support_eq_iff H _ _).mpr ?_⟩
    have heq : (z*lam)⁻¹*mu=y := by
      calc
        _ = z⁻¹*(lam⁻¹*mu) := by simp [mul_comm, mul_left_comm, mul_assoc]
        _ = z⁻¹*(y*z) := by rw [hprod]
        _ = y := by simp [mul_comm, mul_left_comm, mul_assoc]
    simpa only [heq] using hy

end Cosets

def rootSupport (k : ℕ) (lam : ℂˣ) : Set ℂˣ := support (rootsOfUnity k ℂ) lam

theorem rootSupport_scalar_stabilizer (k : ℕ) (lam c : ℂˣ) :
    rootSupport k (c*lam) = rootSupport k lam ↔ c^k=1 := by
  rw [rootSupport, rootSupport, scalar_stabilizer_iff, mem_rootsOfUnity]

theorem rootSupport_stabilizer_inside (k Q : ℕ) (lam : ℂˣ) :
    {c : ℂˣ | c^Q=1 ∧ rootSupport k (c*lam) = rootSupport k lam} =
      (rootsOfUnity (Nat.gcd k Q) ℂ : Set ℂˣ) := by
  ext c
  simp only [Set.mem_ofPred_eq, rootSupport_scalar_stabilizer,
    ← mem_rootsOfUnity, ← rootsOfUnity_inf_rootsOfUnity,
    Subgroup.mem_inf, SetLike.mem_coe]
  exact and_comm

theorem rootSupport_stabilizer_card (k Q : ℕ) [NeZero k] (lam : ℂˣ) :
    Nat.card {c : ℂˣ // c^Q=1 ∧ rootSupport k (c*lam) = rootSupport k lam} =
      Nat.gcd k Q := by
  let : NeZero (Nat.gcd k Q) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left Q (NeZero.pos k))⟩
  have hs := rootSupport_stabilizer_inside k Q lam
  change Nat.card ({c : ℂˣ | c^Q=1 ∧ rootSupport k (c*lam) = rootSupport k lam} : Set ℂˣ) = _
  rw [hs]
  exact Complex.card_rootsOfUnity _

end Feit.ScalarCosetStabilizerR3
