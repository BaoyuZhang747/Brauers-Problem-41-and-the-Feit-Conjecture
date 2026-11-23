import Feit.E7A1D6OriginalRelativeSixPointR58

/-! The three actual node-one E7 wall coordinate calculations.
These are universal identities in the same seven simple-root coordinates.
The D4 and D5 words are explicit products of those simple reflections; their
negative-simple actions are provided for the retained reverser-uniqueness
application. Identification with the SAME actual root action and longest
choices remains a separate original-model application, not an assumed final
quotient action or a new classification. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open scoped Classical BigOperators
namespace Feit.E7A1D6OriginalWallCoordinatesR58
open E7OrderSixLattice E7A1D6OriginalRelativeQuotientR58
  E7A1D6OriginalRelativeSixPointR58

-- Diagnostic wrapper: preserve the command state and print its existing messages
-- before the next top-level command resets that per-command message log.
open Lean Elab Command in
elab "feit_wall_message_flush " label:str " in " body:command : command => do
  try
    elabCommand body
  finally
    let messages := (← get).messages.reportedPlusUnreported.toList
    liftM (m := IO) do
      IO.eprintln ("FEIT_WALL_MESSAGES_BEGIN " ++ label.getString)
      (← IO.getStderr).flush
      for message in messages do
        IO.eprintln (← message.toString)
        (← IO.getStderr).flush
      IO.eprintln ("FEIT_WALL_MESSAGES_END " ++ label.getString)
      (← IO.getStderr).flush

/-- The seven simple reflections, in the original Bourbaki coordinates. -/
def simpleReflection : Fin 7 → RationalSpace → RationalSpace :=
  ![fun x => ![-x 0 + x 2, x 1, x 2, x 3, x 4, x 5, x 6],
    fun x => ![x 0, -x 1 + x 3, x 2, x 3, x 4, x 5, x 6],
    fun x => ![x 0, x 1, -x 2 + x 0 + x 3, x 3, x 4, x 5, x 6],
    fun x => ![x 0, x 1, x 2, -x 3 + x 1 + x 2 + x 4, x 4, x 5, x 6],
    fun x => ![x 0, x 1, x 2, x 3, -x 4 + x 3 + x 5, x 5, x 6],
    fun x => ![x 0, x 1, x 2, x 3, x 4, -x 5 + x 4 + x 6, x 6],
    fun x => ![x 0, x 1, x 2, x 3, x 4, x 5, -x 6 + x 5]]

-- Normalize the seven Cartan components once, before the pointwise reflection proof.
feit_wall_message_flush "cartanPairing_formula" in
private theorem cartanPairing_formula (x : RationalSpace) :
    cartanPairing x = ![2 * x 0 - x 2, 2 * x 1 - x 3,
      2 * x 2 - x 0 - x 3, 2 * x 3 - x 1 - x 2 - x 4,
      2 * x 4 - x 3 - x 5, 2 * x 5 - x 4 - x 6, 2 * x 6 - x 5] := by
  funext i
  fin_cases i
  all_goals norm_num [cartanPairing, CartanMatrix.E₇, Fin.sum_univ_succ,
    Fin.succ, Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE simpleReflection_formula 00_BEFORE_HEADER"
    (← IO.getStderr).flush

feit_wall_message_flush "simpleReflection_formula" in
theorem simpleReflection_formula (i : Fin 7) (x : RationalSpace) :
    simpleReflection i x = x - cartanPairing x i • coordinateVector i := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE simpleReflection_formula 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  rw [cartanPairing_formula]
  funext j
  fin_cases i <;> fin_cases j
  all_goals norm_num [simpleReflection, coordinateVector, Pi.single_apply,
    Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE simpleReflection_formula 20_BODY_COMPLETED"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE simpleReflection_formula 30_AFTER_DECLARATION"
    (← IO.getStderr).flush


private def d4Step (x : RationalSpace) : RationalSpace :=
  simpleReflection 1 (simpleReflection 2 (simpleReflection 3 (simpleReflection 4 x)))

private def d5Step (x : RationalSpace) : RationalSpace :=
  simpleReflection 1 (simpleReflection 2 (simpleReflection 4
    (simpleReflection 3 (simpleReflection 5 x))))

/-- (s2 s3 s4 s5)^3, on the literal original D4 subsystem. -/
def d4Word (x : RationalSpace) : RationalSpace := d4Step (d4Step (d4Step x))

/-- (s2 s3 s5 s4 s6)^4, on the literal original D5 subsystem. -/
def d5Word (x : RationalSpace) : RationalSpace :=
  d5Step (d5Step (d5Step (d5Step x)))

-- Compress each literal step before iterating it; no longest interpretation is used.
feit_wall_message_flush "d4Step_formula" in
private theorem d4Step_formula (x : RationalSpace) :
    d4Step x = ![x 0, x 2 - x 4 + x 5, x 0 + x 1 - x 4 + x 5,
      x 1 + x 2 - x 4 + x 5, x 3 - x 4 + x 5, x 5, x 6] := by
  funext i
  fin_cases i
  · rfl
  · change -x 1 + (-x 3 + x 1 + x 2 + (-x 4 + x 3 + x 5)) =
      x 2 - x 4 + x 5
    ring
  · change -x 2 + x 0 + (-x 3 + x 1 + x 2 + (-x 4 + x 3 + x 5)) =
      x 0 + x 1 - x 4 + x 5
    ring
  · change -x 3 + x 1 + x 2 + (-x 4 + x 3 + x 5) =
      x 1 + x 2 - x 4 + x 5
    ring
  · change -x 4 + x 3 + x 5 = x 3 - x 4 + x 5
    ring
  · rfl
  · rfl

feit_wall_message_flush "d5Step_formula" in
private theorem d5Step_formula (x : RationalSpace) :
    d5Step x = ![x 0, x 2 - x 3 + x 4, x 0 + x 1 - x 3 + x 4,
      x 1 + x 2 - x 3 + x 4, x 1 + x 2 - x 3 + x 4 - x 5 + x 6,
      x 4 - x 5 + x 6, x 6] := by
  funext i
  fin_cases i
  · rfl
  · change -x 1 + (-x 3 + x 1 + x 2 + x 4) = x 2 - x 3 + x 4
    ring
  · change -x 2 + x 0 + (-x 3 + x 1 + x 2 + x 4) =
      x 0 + x 1 - x 3 + x 4
    ring
  · change -x 3 + x 1 + x 2 + x 4 = x 1 + x 2 - x 3 + x 4
    ring
  · change -x 4 + (-x 3 + x 1 + x 2 + x 4) + (-x 5 + x 4 + x 6) =
      x 1 + x 2 - x 3 + x 4 - x 5 + x 6
    ring
  · change -x 5 + x 4 + x 6 = x 4 - x 5 + x 6
    ring
  · rfl

feit_wall_message_flush "d4Word_formula" in
private theorem d4Word_formula (x : RationalSpace) :
    d4Word x = ![x 0, x 0 - x 1 + x 5, 2 * x 0 - x 2 + x 5,
      2 * x 0 - x 3 + 2 * x 5, x 0 - x 4 + 2 * x 5, x 5, x 6] := by
  simp only [d4Word, d4Step_formula]
  funext i
  fin_cases i
  all_goals dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!

feit_wall_message_flush "d5Word_formula" in
private theorem d5Word_formula (x : RationalSpace) :
    d5Word x = ![x 0, 2 * x 0 - x 2 + x 6, 2 * x 0 - x 1 + x 6,
      3 * x 0 - x 3 + 2 * x 6, 2 * x 0 - x 4 + 2 * x 6,
      x 0 - x 5 + 2 * x 6, x 6] := by
  simp only [d5Word, d5Step_formula]
  funext i
  fin_cases i
  all_goals dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE d4Word_simple 00_BEFORE_HEADER"
    (← IO.getStderr).flush

feit_wall_message_flush "d4Word_simple" in
/-- Negative identity on the four actual simple roots in J. -/
theorem d4Word_simple (i : Fin 4) :
    d4Word (coordinateVector (![1, 2, 3, 4] i)) =
      -coordinateVector (![1, 2, 3, 4] i) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE d4Word_simple 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  rw [d4Word_formula]
  fin_cases i <;> funext j
  all_goals fin_cases j
  all_goals norm_num [coordinateVector, Pi.single_apply, Fin.ofNat,
    Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE d4Word_simple 20_BODY_COMPLETED"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE d4Word_simple 30_AFTER_DECLARATION"
    (← IO.getStderr).flush


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE d5Word_simple 00_BEFORE_HEADER"
    (← IO.getStderr).flush

feit_wall_message_flush "d5Word_simple" in
/-- Negative fork interchange on the actual five-root extension by alpha6. -/
theorem d5Word_simple (i : Fin 5) :
    d5Word (coordinateVector (![1, 2, 3, 4, 5] i)) =
      -coordinateVector (![2, 1, 3, 4, 5] i) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE d5Word_simple 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  rw [d5Word_formula]
  fin_cases i <;> funext j
  all_goals fin_cases j
  all_goals norm_num [coordinateVector, Pi.single_apply, Fin.ofNat,
    Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE d5Word_simple 20_BODY_COMPLETED"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE d5Word_simple 30_AFTER_DECLARATION"
    (← IO.getStderr).flush


/-- Reflection in theta=-alpha0; its Cartan covector is the first coordinate. -/
def thetaReflection (x : RationalSpace) : RationalSpace :=
  ![-x 0, x 1 - 2 * x 0, x 2 - 3 * x 0, x 3 - 4 * x 0,
    x 4 - 3 * x 0, x 5 - 2 * x 0, x 6 - x 0]

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE thetaReflection_formula 00_BEFORE_HEADER"
    (← IO.getStderr).flush

feit_wall_message_flush "thetaReflection_formula" in
theorem thetaReflection_formula (x : RationalSpace) :
    thetaReflection x = x - x 0 • integralEmbedding (-affineRoot) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE thetaReflection_formula 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  funext i
  fin_cases i
  all_goals norm_num [thetaReflection, integralEmbedding, rationalCoordinates, affineRoot,
    Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE thetaReflection_formula 20_BODY_COMPLETED"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE thetaReflection_formula 30_AFTER_DECLARATION"
    (← IO.getStderr).flush


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE theta_pairing 00_BEFORE_HEADER"
    (← IO.getStderr).flush

feit_wall_message_flush "theta_pairing" in
theorem theta_pairing (x : RationalSpace) :
    (∑ i, integralEmbedding (-affineRoot) i * cartanPairing x i) = x 0 := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE theta_pairing 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  norm_num [integralEmbedding, rationalCoordinates, affineRoot, cartanPairing,
    CartanMatrix.E₇, Fin.sum_univ_succ, Fin.succ, Fin.ofNat, Fin.ext_iff]
  ring
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE theta_pairing 20_BODY_COMPLETED"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE theta_pairing 30_AFTER_DECLARATION"
    (← IO.getStderr).flush


/-- The three coordinate words whose actual longest interpretation is separate. -/
def wallWord : Fin 3 → RationalSpace → RationalSpace :=
  ![thetaReflection, fun x => d5Word (d4Word x), simpleReflection 6]

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE wallWord_quotient 00_BEFORE_HEADER"
    (← IO.getStderr).flush

feit_wall_message_flush "wallWord_quotient" in
/-- Exact quotient actions on ALL vectors, before any finite permutation model. -/
theorem wallWord_quotient (i : Fin 3) (x : RationalSpace) :
    coordinateMap (wallWord i x) = wallCoordinate i (coordinateMap x) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE wallWord_quotient 10_TACTIC_ENTRY"
      (← IO.getStderr).flush
  fin_cases i
  all_goals simp only [wallWord, Matrix.cons_val_zero, Matrix.cons_val_succ,
    d5Word_formula, d4Word_formula]
  all_goals apply Prod.ext
  all_goals first
    | apply Prod.ext
    | skip
  all_goals norm_num [coordinateMap, wallCoordinate, thetaReflection,
    simpleReflection, Fin.ofNat, Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.ext_iff]
  all_goals try dsimp only [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
    Fin.induction.go, Fin.ofNat]
  all_goals norm_num
  all_goals ring1!
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_WALL_STAGE wallWord_quotient 20_BODY_COMPLETED"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_WALL_STAGE wallWord_quotient 30_AFTER_DECLARATION"
    (← IO.getStderr).flush


end Feit.E7A1D6OriginalWallCoordinatesR58
