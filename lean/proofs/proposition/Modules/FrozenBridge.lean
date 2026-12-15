import Target
import OddEndpoint

open private russoPoint russoCyclicPartner russoBlockStart russoCyclicNet russoTargetArray russoTargetState russoQuotient russoTopOrbit RussoReachable from Target

namespace RussoOdd

private theorem point_eq {n : ℕ} (hn : 0 < n) (label : ℕ) :
    russoPoint n hn label = slot hn (label - 1) := rfl

theorem net_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    russoCyclicNet n hn k = cyclicNet hn k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [russoCyclicNet, cyclicNet, ih]
    rfl

theorem quotient_eq {n : ℕ} (hn : 0 < n) :
    russoQuotient n hn = quotient hn := by
  funext x
  rw [russoQuotient, quotient, net_eq]
  rfl

theorem reachable_eq {n : ℕ} (hn : 0 < n) :
    RussoReachable n hn = Reachable hn := by
  simp only [RussoReachable, Reachable, net_eq]
  rfl

end RussoOdd
