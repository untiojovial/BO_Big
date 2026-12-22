import RheoOED.Ambiguity
import RheoOED.Examples
import RheoOED.Law
import RheoOED.Richardson
import RheoOED.Universality
import RheoOED.RelaxationLaw
import RheoOED.Limit
import RheoOED.SmallNoise
import RheoOED.EqualFreq
import RheoOED.RandomFreq

/-!
# Machine-checked results of "Can oscillatory rheometry distinguish a solid from a slow liquid?"

| Paper | Lean |
|---|---|
| Theorem 1, for noise up to `ε₀` | `RheoOED.affine_rule_optimal` |
| Theorem 2, calibrated case | `RheoOED.closed_form` |
| Theorem 4 | `RheoOED.exact_ambiguity` |
| Lemma 5, every `n`, with uniqueness | `RheoOED.optimal_pattern` |
| Theorem 6, least ambiguity, with explicit `A` and `B` | `RheoOED.small_noise_value` |
| Theorem 6, optimal frequencies | `RheoOED.small_noise_design` |
| Lemma 5, the weights `1/n` and `(2/n) cos²(jπ/2n)` | `RheoOED.pattern_shares` |
| Corollary 7, equal gaps | `RheoOED.equal_gaps` |
| Corollary 7, the ratio: its values for `n = 3, 4, 5`, below `e/2`, tends to `e/2` | `RheoOED.equalRatio_values`, `RheoOED.equalRatio_lt`, `RheoOED.equalRatio_tendsto` |
| Corollary 8, least width | `RheoOED.random_errors_value` |
| Corollary 8, optimal frequencies and fractions | `RheoOED.random_errors_design` |
| Corollary 8, standard error of repeated readings | `RheoOED.randomWidth_eq` |
| Theorem 10, every `n`, with uniqueness | `RheoOED.tilted_chebyshev_optimal` |
| Theorem 11, real or vector readings: least ambiguity | `RheoOED.universal_value` |
| Theorem 11: optimal designs | `RheoOED.universal_design` |
| Theorem 13, prediction of `G(T)` | `RheoOED.prediction` |
| Theorem 13, permanent part | `RheoOED.permanent_part` |
| Theorem 14 (i), (ii): the order `ε^γ`, reached by `⌈M log (1/ε)⌉` frequencies | `RheoOED.fundamental_limit` |
| Theorem 14 (iii): frequencies needed | `RheoOED.frequencies_needed` |
| Theorem 14 (iv): `γ` decreases in `b`, its limit and its size for small `a` | `RheoOED.limit_exponent` |
| Exact example of Section 2 | `RheoOED.readings_equal`, `RheoOED.every_estimator_errs` |

Not formalised: Theorem 1 for large noise, Theorem 2 with unknown instantaneous modulus, the explicit
value of the noise threshold, that optimal designs exist, and in Theorem 14 the value of the constant and
the closed form of the design.
-/
