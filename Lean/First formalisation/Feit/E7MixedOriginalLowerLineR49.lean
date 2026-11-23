import Feit.E7MixedLowerProjectiveLineR49
import Feit.E7MixedLowerCocycleValuesR49
import Feit.E7MixedLowerTwistR49

/-! The original mixed lower line from the literal quotient coordinates and
L,delta generator relations. Cocycle values and twisted invariance are
derived. The original group dictionary, ordinary B-line, and generator
power remain explicit; no lower extension or projective law is supplied. -/
noncomputable section
namespace Feit.E7MixedOriginalLowerLineR49
open CentralCocycleExtension E7MixedQuotientCocycleR48 E7MixedLowerCocycleValuesR49

variable {A Z K : Type*} [Group A] [CommGroup Z] [CommGroup K]

theorem exists_original_lower_line
    (N : Subgroup A) [N.Normal] (f : ℕ) (hf : 2 ∣ f)
    (model : (A ⧸ N) ≃* C2 × Cf f) (s : Z) (hs : s^2=1)
    (B : Subgroup A) [B.Normal] (h : A)
    (hB : ∀ b : B, (model (QuotientGroup.mk' N b.val)).2 = 1)
    (hhfield : (model (QuotientGroup.mk' N h)).2 = Multiplicative.ofAdd (1 : ZMod f))
    (hhdiagonal : (model (QuotientGroup.mk' N h)).1 = 1)
    (L : Subgroup B) (delta : B) (hBL : L ⊔ Subgroup.zpowers delta = ⊤)
    (hLfix : ∀ l : L, conjugationAction B h l.val = l.val)
    (hLdiagonal : ∀ l : L, (model (QuotientGroup.mk' N l.val.val)).1 = 1)
    (hdeltaDiagonal : (model (QuotientGroup.mk' N delta.val)).1 =
      Multiplicative.ofAdd (1 : ZMod 2))
    (p : ℕ) (hp : 0 < p) (hdelta : conjugationAction B h delta = delta^p)
    (iota : Z →* K) (beta : B →* K) (eta : K)
    (hbeta : beta delta = eta) (heta : eta^(p-1)=iota s)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' B h) = ⊤)
    (omega : K)
    (hpower : omega ^ orderOf (QuotientGroup.mk' B h) =
      beta (CyclicQuotientActionExtension.powerElement B h)) :
    ∃ (Q : A → K) (Y : Extension N (originalCocycle f hf model s hs) →* K),
      Q 1 = 1 ∧
      (∀ x y, Q x * Q y =
        iota (originalCocycle f hf model s hs
          (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) * Q (x*y)) ∧
      (∀ b : B, Q b.val = beta b) ∧ Q h = omega ∧
      (∀ x, Y x = iota x.scalar * Q x.base) := by
  let lambda : A →* Z := originalSign N f model s hs
  let lambdaB : B →* K := (iota.comp lambda).comp B.subtype
  have hLsign (l : L) : lambdaB l.val = 1 := by
    change iota (signHom s hs ((model (QuotientGroup.mk' N l.val.val)).1)) = 1
    rw [hLdiagonal,map_one,map_one]
  have hdSign : lambdaB delta = iota s := by
    change iota (signHom s hs ((model (QuotientGroup.mk' N delta.val)).1)) = iota s
    rw [hdeltaDiagonal]
    have he : signHom s hs (Multiplicative.ofAdd (1 : ZMod 2)) = s := by
      simpa only [Nat.cast_one,pow_one] using signHom_nat s hs 1
    rw [he]
  have hsK : (iota s)^2=1 := by rw [← map_pow,hs,map_one]
  have htwist := E7MixedLowerTwistR49.original_twist L delta hBL
    (conjugationAction B h) hLfix p hp hdelta beta lambdaB hLsign
    eta (iota s) hbeta hdSign hsK heta
  exact E7MixedLowerProjectiveLineR49.exists_original_projective_line
    N (originalCocycle f hf model s hs) B h iota beta
    (left_base N f hf model s hs B hB) lambda
    (fun b => left_generator N f hf model s hs h hhfield b.val)
    (right_generator N f hf model s hs h hhdiagonal)
    htwist hgen omega hpower

#check exists_original_lower_line

/-- The original displayed monomial formula follows from the constructed
factor law; no normal-form or factor-law premise is hidden in the value. -/
theorem original_monomial_value
    (N : Subgroup A) [N.Normal] (f : ℕ) (hf : 2 ∣ f)
    (model : (A ⧸ N) ≃* C2 × Cf f) (s : Z) (hs : s^2=1)
    (B : Subgroup A) (h : A)
    (hB : ∀ b : B, (model (QuotientGroup.mk' N b.val)).2 = 1)
    (hhdiagonal : (model (QuotientGroup.mk' N h)).1 = 1)
    (iota : Z →* K) (beta : B →* K) (Q : A → K)
    (hQ1 : Q 1=1)
    (hQmul : ∀ x y, Q x * Q y = iota (originalCocycle f hf model s hs
      (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) * Q (x*y))
    (hQB : ∀ b : B, Q b.val=beta b)
    (omega : K) (hQh : Q h=omega)
    (c u delta : B) (r t v k : ℕ) :
    Q ((c.val^r*u.val^t*delta.val^v)*h^k) =
      beta c^r * beta u^t * beta delta^v * omega^k := by
  have hQpow : ∀ n : ℕ, Q (h^n)=omega^n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using hQ1
    | succ n ih =>
        have he := hQmul (h^n) h
        rw [right_generator N f hf model s hs h hhdiagonal,map_one,one_mul,ih,hQh] at he
        simpa only [pow_succ] using he.symm
  let b : B := c^r*u^t*delta^v
  have he := hQmul b.val (h^k)
  rw [left_base N f hf model s hs B hB b,map_one,one_mul,hQB,hQpow] at he
  change Q (b.val*h^k) = _
  rw [← he]
  simp only [b,map_mul,map_pow]

#check original_monomial_value
end Feit.E7MixedOriginalLowerLineR49
