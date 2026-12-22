import RheoOED.Ambiguity
import RheoOED.Examples
import RheoOED.Law
import RheoOED.Richardson
import RheoOED.Universality
import RheoOED.RelaxationLaw
import RheoOED.LimitUpper

/-!
# Machine-checked results of "Can oscillatory rheometry distinguish a solid from a slow liquid?"

| Paper | Lean |
|---|---|
| Theorem 1, for noise up to `ε₀` | `RheoOED.affine_rule_optimal` |
| Theorem 2, calibrated case | `RheoOED.closed_form` |
| Theorem 4 | `RheoOED.exact_ambiguity` |
| Lemma 5, every `n`, with uniqueness | `RheoOED.optimal_pattern` |
| Theorem 10, every `n`, with uniqueness | `RheoOED.tilted_chebyshev_optimal` |
| Theorem 11, real or vector readings: least ambiguity | `RheoOED.universal_value` |
| Theorem 11: optimal designs | `RheoOED.universal_design` |
| Theorem 13, prediction of `G(T)` | `RheoOED.prediction` |
| Theorem 13, permanent part | `RheoOED.permanent_part` |
| Exact example of Section 2 | `RheoOED.readings_equal`, `RheoOED.every_estimator_errs` |

Not formalised: Theorem 1 for large noise, Theorem 2 with unknown instantaneous modulus, the explicit
value of the noise threshold, and Theorem 6 (the limit `ε → 0` that turns the ambiguity into the cost
minimised in Lemma 5), and Theorem 14.
-/
