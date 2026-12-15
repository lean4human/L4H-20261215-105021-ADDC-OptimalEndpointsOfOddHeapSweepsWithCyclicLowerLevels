import Mathlib

/-!
Draft target for Russo, arXiv:2611.22780v1, §10 item 2, printed page 20.
The proposition below states the fixed-cyclic lower-level question.
-/

private abbrev RussoState (n : ℕ) := Equiv.Perm (Fin n)

/-- Convert a printed label in the range from one through `n` to a `Fin n` point. -/
private def russoPoint (n : ℕ) (hn : 0 < n) (label : ℕ) : Fin n :=
  ⟨(label - 1) % n, Nat.mod_lt _ hn⟩

/-- Definition 3 in printed, one-based positions and rounds. -/
private def russoCyclicPartner (level round : ℕ) : ℕ :=
  if level = 2 ∨ level % 2 = 1 then 1
  else if round = 1 then level - 1
  else if round = level - 1 then 1
  else round

/-- Start of block `j`, after `j` lower calls and their interleaved swaps. -/
private def russoBlockStart {n rounds : ℕ} (top : Fin n) (lower : RussoState n)
    (partners : Fin rounds → Fin n) (j : ℕ) : RussoState n :=
  ((List.finRange rounds).take j).foldl
    (fun start round => Equiv.swap (partners round) top * lower * start) 1

/-- Net of a literal cyclic call restricted to the first `level` positions. -/
private def russoCyclicNet (n : ℕ) (hn : 0 < n) : ℕ → RussoState n
  | 0 => 1
  | rounds + 1 =>
      let lower := russoCyclicNet n hn rounds
      let top := russoPoint n hn (rounds + 1)
      let partners : Fin rounds → Fin n :=
        fun i => russoPoint n hn (russoCyclicPartner (rounds + 1) (i.val + 1))
      lower * russoBlockStart top lower partners rounds

/-- The array in Proposition 21, viewed as a position-to-item function. -/
private def russoTargetArray (n : ℕ) (hn : 0 < n) (position : Fin n) : Fin n :=
  if n % 4 = 1 ∧ position.val = n - 2 then russoPoint n hn 1
  else if n % 4 = 1 ∧ position.val = n - 1 then russoPoint n hn 2
  else russoPoint n hn (n - position.val)

/-- The inverse of the target array on the stated odd sizes. -/
private def russoTargetState (n : ℕ) (hn : 0 < n) (item : Fin n) : Fin n :=
  if n % 4 = 1 ∧ item.val = 0 then russoPoint n hn (n - 1)
  else if n % 4 = 1 ∧ item.val = 1 then russoPoint n hn n
  else russoPoint n hn (n - item.val)

private def russoQuotient (n : ℕ) (hn : 0 < n) (item : Fin n) : Fin n :=
  ((russoCyclicNet n hn (n - 1)) ^ n).symm (russoTargetState n hn item)

/-- Successive visits from the top point, through the last point before return. -/
private def russoTopOrbit (n : ℕ) (hn : 0 < n) : List (Fin n) :=
  (if n % 4 = 3 then [n, n - 1, 1] else [n, n - 1, 1, n - 2, 2]).map (russoPoint n hn)

/-- Distinct parked items are equivalent to full enumeration by §6.1,
since the lower cyclic schedule is valid. -/
private def RussoReachable (n : ℕ) (hn : 0 < n) : Prop :=
  let lower := russoCyclicNet n hn (n - 1)
  let top := russoPoint n hn n
  ∃ partners : Fin (n - 1) → Fin n,
    (∀ i, (partners i).val < n - 1) ∧
    Function.Injective (fun j : Fin n => (russoBlockStart top lower partners j.val).symm top) ∧
    (∀ position : Fin n,
      (lower * russoBlockStart top lower partners (n - 1)).symm position =
        russoTargetArray n hn position)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), 3 ≤ n → n % 2 = 1 →
    let orbit := russoTopOrbit n hn
    orbit.Nodup ∧ orbit.map (russoQuotient n hn) = orbit.drop 1 ++ orbit.take 1 ∧
      (RussoReachable n hn ↔ n = 3 ∨ n = 5)

