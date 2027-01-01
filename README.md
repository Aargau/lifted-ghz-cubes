# Improved Bounds on Lifted Affine GHZ Cubes via Parity-Section Energy Certificates

Companion repository for *Improved Bounds on Lifted Affine GHZ Cubes via Parity-Section Energy Certificates* (v2, Justin Bronder, January 1, 2027; `hexagon:2701.00939`).

## Main Results

Let $S \subseteq (\mathbb{Z}/4\mathbb{Z})^{N}$ be any nonempty partial parity section ($\pi_2|_S : S \to \mathbb{F}_2^{N}$ injective) of cardinality $M = |S|$, such as Grenfell's lifted winning-pair set in $(\mathbb{Z}/4\mathbb{Z})^{2n}$ (`hexagon:2701.00558v1`, Section 6).

1. **Partial Parity-Section Energies (Theorem 1.1):** Conditional on the three verified pure-Shannon $Q_7$ linear-entropy identities (`cert_q7_k2_8_3.json`, `cert_q7_k3_sheared_66_19.json`, and `cert_q7_k8_sheared_33_4.json`),
   $$E_3(S) \le M^{66/19}, \qquad E_8(S) \le M^{33/4}, \qquad E_2(S) \le \min\!\left(M^{5/2} 2^{n/3},\; M^{52/19}\right) \quad (N = 2n),$$
   with exact regime crossover at $\log_2 M = \frac{38}{27} n$.
2. **Lifted Affine $d$-Cubes in the Disjoint-Mask Window (Theorem 1.2):** For every $d \ge 2$ with $k = \lceil \log_2(d+1) \rceil$ satisfying $2^{k-1} \le d \le 3 \cdot 2^{k-2} - 1$ ($d \in \{2, 4, 5, 8, 9, 10, 11, \dots\}$),
   $$C_d(S) \le M^{k-2} E_2(S) \le M^{k-2} \min\!\left(M^{5/2} 2^{n/3},\; M^{52/19}\right),$$
   saving $\frac{5}{12} n$ bits at $\log_2 M = \frac{3}{2} n$ (versus $0$ in Grenfell Corollary 6), increasing the above-threshold slope from $\gamma = \frac{24891}{729773} \approx 0.0341$ to $\frac{1}{2}$, and retaining an ambient-$n$-free saving of $\frac{5}{19} \log_2 M$ bits for all $M \ge 2$.
3. **Sharpness & Endpoint Obstruction (Theorem 1.3):** Any disjoint-pair $k$-mask reduction requires $d \le 3 \cdot 2^{k-2} - 1$ by pigeonhole, and $S_{m,2n} = \{0,1\}^m \times \{0\}^{2n-m} \subseteq (\mathbb{Z}/4\mathbb{Z})^{2n}$ satisfies $C_d(S_{m,2n}) = [2(d+1)]^m$, matching $M^{k+1}$ exactly at every endpoint $d = 2^k - 1$ ($d = 3, 7, 15, \dots$).
4. **Complete All-Dimension Non-Endpoint Saving (Theorem 1.4, added in v2):** For every fixed $k \ge 2$, there exists $\epsilon_k > 0$ (independent of $S$ and $N$) such that $C_d(S) \le M^{k + 1 - \epsilon_k}$ across the *entire* non-endpoint range $2^{k-1} \le d \le 2^k - 2$, completing an exact universal dichotomy: a uniform power saving below $M^{k+1}$ holds over all nonempty partial parity sections $S \subseteq (\mathbb{Z}/4\mathbb{Z})^N$ and ambient dimensions $N$ if and only if $d \ne 2^k - 1$. Using a slice-plus-vertex reduction and a per-set moment-boosting recurrence via $6J \le 11P_3 + 13A_3$, we obtain $\epsilon_2 = \frac{5}{19}$, $\epsilon_3 = \frac{71}{11072}$ ($C_6(S) \le M^{44217/11072}$, with one-shot $C_6(S) \le M^{4 - 1/400}$ from $E_8 \le M^{33/4}$), and $\epsilon_4 > 10^{-7}$; an independent certificate-free elementary proof via $4J \le 11h + 2i$ yields $\epsilon_2 = \frac{1}{4}$ and $\epsilon_3 = \frac{28973}{21301913}$.

**Scope limits:** The bounds apply to *lifted* affine cubes in $(\mathbb{Z}/4\mathbb{Z})^N$ and use only parity injectivity; they do not improve Grenfell's binary quadruple bound (Theorem 5) or the unrestricted classical GHZ parallel-repetition exponent. The constants $\epsilon_k$ are not uniform in $k$, and beating $M^3$ at $d = 3$ is impossible for dyadic sizes $M = 2^m \le 2^n$ even on genuine GHZ winning sets (above $2^n$ it requires GHZ winning-set compatibility beyond parity injectivity).

## Verification

### 1. Pure-stdlib zero-float Python verifier

```powershell
python -I -B verifiers/verify_lifted_ghz_cubes.py --selftest
```

Replays all three pure-Shannon $Q_7$ certificates (`8/3`, sheared `66/19`, and sheared `33/4` with zero $2$-torsion rows), verifies all crossover/comparison constants, mask disjointness (256 in-window dimensions in $2 \le d \le 512$), boolean-ring recovery ($d \le 64$), exhaustive finite partial sections ($N = 1, 2$: `632` sections, `53,900` ordered 6-cubes, grouped bounds through $k = 6$), genuinely non-degenerate nonlinear-carry slice-plus-vertex round trips at $d = 6$ ($N = 6, M = 64$) and $d = 14$ ($N = 14, M = 16,384$), both moment-boosting recurrences and all `64` scalar $(\mathbb{Z}/4\mathbb{Z})^3$ dependencies, Boolean-cube endpoint counts, and confirms `12/12` negative-control mutants raise `VerificationError` in-process.

### 2. Zero-import Lean 4.37.1 formalization

```powershell
cd lean
lake build LiftedGhzCubes Verify
```

Compiles all `26` exported supporting theorems in `LiftedGhzCubes.lean` (`0 sorry`, `0 native_decide`, `autoImplicit = false`, `relaxedAutoImplicit = false`) and confirms via `#guard_msgs in #print axioms` in `Verify.lean` that every theorem uses only Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`). Lean formalizes Lemma 3.1 (on $\mathbb{N}$ representatives), top-two-bit disjointness/nonemptiness, Theorem 1.3(a) in full, the 1D Boolean-cube characterization, the cleared-denominator crossover/saving/moment-boosting integer inequalities, and the slice-intersection/disjointness identities; the three underlying $5$-variable pure-Shannon $Q_7$ certificates are verified by the zero-float Python verifier, while the injectivity of $\Phi$ and of the slice-plus-vertex map, $C_d \le M^{k-2} E_2$, $m$-dimensional product enumeration, and Hölder/entropy derivations are hand proofs with Python spot checks.

## Repository Layout

- `paper/lifted_ghz_cubes.tex`, `paper/lifted_ghz_cubes.pdf` — Authoritative manuscript (v2)
- `lean/LiftedGhzCubes.lean`, `lean/Verify.lean` — Zero-import Lean 4.37.1 proofs (`26` guarded theorems) and axiom audit
- `verifiers/verify_lifted_ghz_cubes.py`, `verifiers/cert_q7_k2_8_3.json`, `verifiers/cert_q7_k3_sheared_66_19.json`, `verifiers/cert_q7_k8_sheared_33_4.json`, `verifiers/README.txt` — Pure-stdlib zero-float verifier (`6` suites + `12` mutants) and certificates
- `.github/workflows/verify.yml` — Continuous integration (Lean 4.37.1 + Python AST/verifier)
