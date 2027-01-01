# Improved Bounds on Lifted Affine GHZ Cubes via Parity-Section Energy Certificates

Companion repository for *Improved Bounds on Lifted Affine GHZ Cubes via Parity-Section Energy Certificates* (Justin Bronder, January 1, 2027).

## Main Results

Let $S \subseteq (\mathbb{Z}/4\mathbb{Z})^{2n}$ be any nonempty partial parity section ($\pi_2|_S : S \to \mathbb{F}_2^{2n}$ injective) of cardinality $M = |S|$, such as Grenfell's lifted winning-pair set in `hexagon:2701.00558v1` (Section 6).

1. **Partial Parity-Section Energies (Theorem 1.1):** Conditional on the two verified pure-Shannon $Q_7$ linear-entropy identities (`verifiers/cert_q7_k2_8_3.json` and `verifiers/cert_q7_k3_sheared_66_19.json`),
   $$E_3(S) \le M^{66/19} \qquad \text{and} \qquad E_2(S) \le \min\!\left(M^{5/2} 2^{n/3},\; M^{52/19}\right),$$
   with exact regime crossover at $\log_2 M = \frac{38}{27} n$.
2. **Lifted Affine $d$-Cubes in the Disjoint-Mask Window (Theorem 1.2):** For every $d \ge 2$ with $k = \lceil \log_2(d+1) \rceil$ satisfying $2^{k-1} \le d \le 3 \cdot 2^{k-2} - 1$ ($d \in \{2, 4, 5, 8, 9, 10, 11, \dots\}$),
   $$C_d(S) \le M^{k-2} E_2(S) \le M^{k-2} \min\!\left(M^{5/2} 2^{n/3},\; M^{52/19}\right),$$
   saving $\frac{5}{12} n$ bits at $\log_2 M = \frac{3}{2} n$ (versus $0$ in Grenfell Corollary 6), increasing the above-threshold slope from $\gamma = \frac{24891}{729773} \approx 0.0341$ to $\frac{1}{2}$, and retaining an ambient-$n$-free saving of $\frac{5}{19} \log_2 M$ bits for all $M \ge 2$.
3. **Sharpness & Endpoint Obstruction (Theorem 1.3):** Any disjoint-pair $k$-mask reduction requires $d \le 3 \cdot 2^{k-2} - 1$ by pigeonhole, and $S_{m,2n} = \{0,1\}^m \times \{0\}^{2n-m} \subseteq (\mathbb{Z}/4\mathbb{Z})^{2n}$ satisfies $C_d(S_{m,2n}) = [2(d+1)]^m$, matching $M^{k+1}$ exactly at every endpoint $d = 2^k - 1$ ($d = 3, 7, 15, \dots$).

**Scope limits:** The bounds apply to *lifted* affine cubes in $(\mathbb{Z}/4\mathbb{Z})^{2n}$ and use only parity injectivity; they do not improve Grenfell's binary quadruple bound (Theorem 5) or the unrestricted classical GHZ parallel-repetition exponent, and beating $M^{k+1}$ at $d = 3$ requires GHZ winning-set compatibility beyond parity injectivity.

## Verification

### 1. Pure-stdlib zero-float Python verifier

```powershell
python -I -B verifiers/verify_lifted_ghz_cubes.py --selftest
```

Replays both pure-Shannon $Q_7$ certificates, verifies all crossover/comparison constants, mask disjointness (256 in-window dimensions in $2 \le d \le 512$), boolean-ring recovery ($d \le 64$), exhaustive finite partial sections ($N = 1, 2$), exact cube counts ($d = 2, 4, 5$), and Boolean-cube endpoint counts, and confirms `8/8` negative-control mutants raise `VerificationError` in-process.

### 2. Zero-import Lean 4.37.1 formalization

```powershell
cd lean
lake build LiftedGhzCubes Verify
```

Compiles all `18` exported supporting theorems in `LiftedGhzCubes.lean` (`0 sorry`, `0 native_decide`) and confirms via `#guard_msgs in #print axioms` in `Verify.lean` that every theorem uses only Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`). Lean formalizes Lemma 3.1 (on $\mathbb{N}$ representatives), top-two-bit disjointness/nonemptiness, Theorem 1.3(a) in full, the 1D Boolean-cube characterization, and the cleared-denominator integer bounds; the two underlying $5$-variable pure-Shannon $Q_7$ certificates are verified by the zero-float Python verifier, while the injectivity of $\Phi$, $C_d \le M^{k-2} E_2$, and $m$-dimensional product enumeration are hand proofs with Python spot checks.

## Repository Layout

- `paper/lifted_ghz_cubes.tex`, `paper/lifted_ghz_cubes.pdf` — Authoritative manuscript
- `lean/LiftedGhzCubes.lean`, `lean/Verify.lean` — Zero-import Lean 4.37.1 proofs and guarded axiom audit
- `verifiers/verify_lifted_ghz_cubes.py`, `verifiers/cert_q7_k2_8_3.json`, `verifiers/cert_q7_k3_sheared_66_19.json`, `verifiers/README.txt` — Pure-stdlib zero-float verifier and certificates
- `.github/workflows/verify.yml` — Continuous integration (Lean 4.37.1 + Python AST/verifier)
