import Feit.SwappedFiniteFieldCarrier
import Feit.B3FaithfulNormLiftsR43

/-! The higher-B original two-coordinate norm calculation, transported to
the SAME embedded torus and positive field operator in the actual actor.
The finite-field norm is proved by the retained SwappedFiniteFieldNorm;
it is not supplied here as a cited surjectivity or desired-lift premise.
The torus embedding, covariance and its commutation with the actual M
remain explicit original geometric interpretation data. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBPairedSwappedNormLiftR54
open SwappedFiniteFieldCarrier SwappedFiniteFieldNorm

variable (K E : Type) [Field K] [Field E] [Algebra K E] [Finite E]
  (p : ℕ) (hcard : Nat.card K = p ^ 2)

/-- The retained unordered automorphism norm is this literal ordered norm. -/
theorem normProduct_eq (z : Eˣ × Eˣ) (k : ℕ) :
    FiniteTorusNormR3.normProduct
      (cyclicAction K E p hcard (Multiplicative.ofAdd (1 : ZMod (period K E)))) k z =
      LangNormCarrier.twistedProduct (action p) z k := by
  induction k with
  | zero => simp [LangNormCarrier.twistedProduct]
  | succ k ih =>
    rw [FiniteTorusNormR3.normProduct_succ, LangNormCarrier.twistedProduct, ih]
    congr 1
    rw [FiniteTorusCharacterFourierR3.aut_pow_apply]
    have he :
        (cyclicAction K E p hcard (Multiplicative.ofAdd (1 : ZMod (period K E))) :
          (Eˣ × Eˣ) → (Eˣ × Eˣ)) = action p :=
      funext (action_generator K E p hcard)
    rw [he]

/-- Powers retain the same actual prime-field torus point. -/
theorem basePair_pow (d : Kˣ) (k : ℕ) :
    basePair K E p (d ^ k) = basePair K E p d ^ k := by
  apply Prod.ext <;> simp [basePair, map_pow, ← pow_mul, Nat.mul_comm]

variable {A : Type} [Group A] (N M : Subgroup A) [N.Normal]
  (iota : Eˣ × Eˣ →* A) (phi : A)
  (hF : ∀ t, phi * iota t = iota (action p t) * phi)
  (hTN : ∀ t, iota t ∈ N)
  (hTM : ∀ t, iota t ∈ Subgroup.centralizer (M : Set A))
  (hphiM : phi ∈ Subgroup.centralizer (M : Set A))
  (hphi : phi ^ period K E = 1)
  (d : Kˣ) (dA : A) (hbase : iota (basePair K E p d) = dA)

include hcard hF hTN hTM hphiM hphi hbase in
/-- The actual finite-field norm derives all three required lift clauses.
The power target is the SAME dA used in the original prime-field carrier. -/
theorem exists_original_lift (m j : ℕ) :
    ∃ x : Eˣ,
      QuotientGroup.mk' N (iota (x, 1) * phi) = QuotientGroup.mk' N phi ∧
      iota (x, 1) * phi ∈ Subgroup.centralizer (M : Set A) ∧
      (iota (x, 1) * phi) ^ period K E = dA ^ (m * j) := by
  obtain ⟨x, hx⟩ := SwappedFiniteFieldNorm.exists_norm K E p hcard (d ^ (m * j))
  refine ⟨x, ?_, (Subgroup.centralizer (M : Set A)).mul_mem (hTM (x, 1)) hphiM, ?_⟩
  · have hn : QuotientGroup.mk' N (iota (x, 1)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hTN (x, 1))
    rw [map_mul, hn, one_mul]
  · let psi := cyclicAction K E p hcard
      (Multiplicative.ofAdd (1 : ZMod (period K E)))
    have hFp (t : Eˣ × Eˣ) : phi * iota t = iota (psi t) * phi := by
      simpa only [psi, action_generator] using hF t
    rw [B3FaithfulNormLiftsR43.lift_power psi iota phi hFp]
    change iota (FiniteTorusNormR3.normProduct
      (cyclicAction K E p hcard (Multiplicative.ofAdd (1 : ZMod (period K E))))
      (period K E) (x, 1)) * phi ^ period K E = _
    rw [normProduct_eq, hx, hphi, mul_one]
    change iota (basePair K E p (d ^ (m * j))) = dA ^ (m * j)
    rw [basePair_pow, map_pow, hbase]

end Feit.HigherBPairedSwappedNormLiftR54
