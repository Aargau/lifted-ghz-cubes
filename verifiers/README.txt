Lifted Affine GHZ Cubes (v2) — Reproducibility & Verifier Guide
===============================================================

1. Pure-Stdlib Zero-Float Python Verifier (Python 3.10+, zero third-party deps)
-------------------------------------------------------------------------------
From the repository root:

    python -I -B verifiers/verify_lifted_ghz_cubes.py --selftest

Checks performed (using only `fractions.Fraction`, `int`, and `ast`):
  - AST Zero-Float Audit: rejects any float literal, `float(...)` call, or float attribute.
  - Suite 1: Replays all three bundled pure-Shannon Q7 Howell-submodule & Pontryagin-meet
    certificates directly on arbitrary partial parity sections S <= (Z/4Z)^N of size M:
      * `cert_q7_k2_8_3.json` (scale 12) -> E_2(S) <= M^(5/2) 2^(N/6) (= M^(5/2) 2^(n/3) for N=2n);
      * `cert_q7_k3_sheared_66_19.json` (scale 19, zero 2-torsion rows) -> E_3(S) <= M^(66/19),
        yielding E_2(S) <= M^(52/19) via Cauchy-Schwarz;
      * `cert_q7_k8_sheared_33_4.json` (scale 8, zero 2-torsion rows) -> E_8(S) <= M^(33/4).
  - Suite 2: Exact rational crossover log_2 M = (38/27) n, saving (5/12) n bits at
    log_2 M = (3/2) n, slope 1/2 > gamma = 24891/729773 (Grenfell 2701.00558v1 Cor. 6),
    and full-section recovery (8/3)(2n).
  - Suite 3: Disjoint top-two binary bit masks for all 256 in-window dims in 2 <= d <= 512,
    pigeonhole overlap at d = 3, 6, 12, and constructive boolean-ring singleton recovery for
    all in-window d <= 64.
  - Suite 4: Exhaustive verification across all 8 (N = 1) and 624 (N = 2) nonempty partial
    parity sections, plus exact ordered d-cube enumeration and mask-map injectivity tests
    for d = 2, 4, 5 on concrete partial sections in (Z/4Z)^2 and (Z/4Z)^3.
  - Suite 5: Exact brute-force verification of C_d({0, 1}) = 2(d + 1) (d = 1..6) and
    C_d({0, 1}^2) = [2(d + 1)]^2 (d = 1..4, including C_3({0, 1}^2) = 64 = M^3), plus
    2 * ((2^k - 1) + 1) = 2^(k + 1) for k = 1..10.
  - Suite 6 (v2): Exact rational verification of both moment-boosting recurrences
    (6J -> eps_3 = 71/11072, C_6 <= M^(44217/11072), eps_4 > 10^-7; elementary 4J ->
    eps_3 = 28973/21301913) and all 64 scalar (Z/4Z)^3 dependencies; exhaustive verification
    of all 632 partial sections and 53,900 ordered 6-cubes (N = 1, 2) plus grouped bound
    through k = 6; and genuinely non-degenerate nonlinear-carry slice-plus-vertex round trips at
    d = 6 (N = 6, M = 64) and d = 14 (N = 14, M = 16,384).
  - Adversarial Mutation Self-Tests (`--selftest`): 12/12 injected-falsehood mutants rejected.

2. Zero-Import Lean 4.37.1 Formalization (`lean/`)
--------------------------------------------------
From `lean/`:

    lake build LiftedGhzCubes Verify

Builds all 26 exported supporting theorems in `LiftedGhzCubes.lean` (zero Mathlib dependency,
0 `sorry`, 0 `native_decide`, `autoImplicit = false`, `relaxedAutoImplicit = false`) and
verifies via `#guard_msgs in #print axioms` in `Verify.lean` that every exported theorem uses
only Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`).
