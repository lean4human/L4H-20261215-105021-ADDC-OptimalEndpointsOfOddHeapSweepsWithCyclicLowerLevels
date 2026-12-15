import Target
import FrozenBridge

open private russoQuotient russoTopOrbit RussoReachable from Target

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn h3 ho
  obtain ⟨hnodup, hmap⟩ := RussoOdd.orbit_result hn h3 ho
  refine ⟨hnodup, ?_, ?_⟩
  · change (RussoOdd.endpointOrbit hn).map (russoQuotient n hn) = _
    rw [RussoOdd.quotient_eq hn]
    exact hmap
  · rw [RussoOdd.reachable_eq hn]
    exact RussoOdd.reachability hn h3 ho
