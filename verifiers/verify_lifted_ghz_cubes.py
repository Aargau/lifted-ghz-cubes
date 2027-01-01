#!/usr/bin/env python3
"""Standalone AST-enforced ZERO-FLOAT exact rational verifier for:
  *Improved Bounds on Lifted Affine GHZ Cubes via Parity-Section Energy Certificates* (v2)

Verifies six suites plus a 12-mutant adversarial negative-control `--selftest`:
  1. Suite 1 (Pure-Shannon Q7 Certificates):
     - Exact Howell-submodule & Pontryagin-meet verification of `cert_q7_k2_8_3.json`
       (19 inequalities, 20 equalities, scale 12), confirming exact cancellation to
       `2 H(A, B) - H(A + B)` and inspecting the exact 3 `CAP` rows
       `16 H(D) + 2 H(2D + 2T) + 7 H(B, C)` -> `12 log_2 E_2(S) <= 30 log_2 M + 2 N`
       (so `E_2(S) <= M^(5/2) 2^(N/6)`, and `M^(5/2) 2^(n/3)` for `N = 2n`).
     - Exact Howell-submodule & Pontryagin-meet verification of `cert_q7_k3_sheared_66_19.json`
       (26 inequalities, 29 equalities, scale 19) under Grenfell's sheared coordinates
       `(U, V) = (X_1, Y_1 - X_1)`, confirming exact cancellation to `3 H(U, V) - 2 H(V)`
       and confirming ZERO 2-torsion `CAP` rows (`39 H(U) + 27 H(U + V)` only) ->
       `19 log_2 E_3(S) <= 66 log_2 M` independent of `N`, whence `E_2(S) <= M^(52/19)`
       by Cauchy-Schwarz.
     - Exact Howell-submodule & Pontryagin-meet verification of `cert_q7_k8_sheared_33_4.json`
       (27 inequalities, 24 equalities, scale 8) under sheared coordinates, confirming exact
       cancellation to `8 H(U, V) - 7 H(V)` and ZERO 2-torsion `CAP` rows (`44 H(U) + 22 H(U + V)`
       only) -> `8 log_2 E_8(S) <= 66 log_2 M`, i.e., `E_8(S) <= M^(33/4)` independent of `N`.
  2. Suite 2 (Crossover & Grenfell Corollary 6 Comparison):
     - Exact `Fraction` check of crossover `log_2 M / n = 38/27`, saving `(5/12) n` bits
       at `log_2 M = (3/2) n`, slope `1/2 > gamma = 24891/729773` (Grenfell `2701.00558v1`
       Corollary 6), small-M saving `(5/19) log_2 M`, and full-section recovery `(8/3)(2n)`.
  3. Suite 3 (Disjoint-Mask Window, Pigeonhole Sharpness & Boolean-Ring Recovery):
     - Checks top-two bit mask disjointness and nonemptiness across all `2 <= d <= 512` in
       `2^(k-1) <= d <= 3 * 2^(k-2) - 1`; verifies exact pigeonhole failure above `3 * 2^(k-2) - 1`
       for `k = 2, 3, 4`; constructively recovers all singletons `{j}` via symmetric difference
       and intersection from `{empty, B_0, ..., B_{k-1}}`.
  4. Suite 4 (Finite Partial Parity Sections & Exact Cube Injection):
     - Exhaustive verification over all nonempty partial parity sections in `(Z/4Z)^1` (8 sets)
       and `(Z/4Z)^2` (624 sets) that `E_2(S)^6 <= M^15 * 2^N`, `E_2(S)^19 <= M^52`, and
       `E_3(S)^19 <= M^66`.
     - Exact enumeration of ordered affine `d`-cubes (`d = 2, 4, 5`) on concrete partial sections
       in `(Z/4Z)^2` and `(Z/4Z)^3`, confirming injectivity of the mask-and-parallelogram map
       and `C_d(S) <= M^(k-2) E_2(S)` (with `C_2(S) = E_2(S)`).
  5. Suite 5 (Exact Boolean-Cube Endpoint Obstruction):
     - Brute-force verification of `C_d({0, 1}) = 2(d + 1)` (`d = 1..6`),
       `C_d({0, 1}^2) = [2(d + 1)]^2` (`d = 1..4`, including `C_3({0, 1}^2) = 64 = M^3`),
       and the endpoint arithmetic identity `2 * ((2^k - 1) + 1) = 2^(k + 1)` for `k = 1..10`.
  6. Suite 6 (All-Non-Endpoint Dichotomy, v2):
     - Exact `Fraction` check of both moment-boosting recurrences (`6J -> eps_3 = 71/11072`,
       `C_6 <= M^(44217/11072)`, `eps_4 > 10^-7`; elementary `4J -> eps_3 = 28973/21301913`)
       and all 64 scalar `(Z/4Z)^3` functional dependencies;
     - Exhaustive check across all 632 nonempty partial sections (`N = 1, 2`) and 53,900 ordered
       6-cubes plus grouped bounds through `k = 6`, and genuinely non-degenerate nonlinear-carry
       slice-plus-vertex round trips at `d = 6` (`N = 6, M = 64`) and `d = 14` (`N = 14, M = 16,384`).
  7. 12-mutant adversarial negative-control `--selftest`.
"""

from __future__ import annotations
import argparse
import ast
from collections import Counter
import copy
from fractions import Fraction as F
from functools import lru_cache
import itertools
import json
from pathlib import Path
import sys


FORBIDDEN_FLOAT = "fl" + "oat"


class VerificationError(Exception):
    """Raised whenever any exact mathematical, certificate, or AST check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def enforce_zero_float_src(src: str, filename: str = "<source>") -> int:
    tree = ast.parse(src, filename=filename)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden float constant at {filename}:{getattr(node, 'lineno', -1)}"
            )
        if isinstance(node, ast.Name) and node.id == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden float identifier at {filename}:{getattr(node, 'lineno', -1)}"
            )
        if isinstance(node, ast.Attribute) and node.attr == FORBIDDEN_FLOAT:
            raise VerificationError(
                f"Forbidden float attribute at {filename}:{getattr(node, 'lineno', -1)}"
            )
    return nodes


# ---------------------------------------------------------------------------
# Howell normal form & Pontryagin meet over (Z/4Z)^5
# ---------------------------------------------------------------------------

def howell_z4(rows: list[tuple[int, ...]] | tuple[tuple[int, ...], ...], M: int) -> tuple[tuple[int, ...], ...]:
    mat = [[x % 4 for x in r] for r in rows if any(x % 4 != 0 for x in r)]
    if not mat:
        return ()
    out: list[list[int]] = []
    for col in range(M):
        if not mat:
            break
        unit_rows = [i for i, r in enumerate(mat) if r[col] % 2 == 1]
        two_rows = [i for i, r in enumerate(mat) if r[col] == 2]
        if unit_rows:
            piv = mat.pop(unit_rows[0])
            if piv[col] == 3:
                piv = [(-x) % 4 for x in piv]
            new_mat = []
            for r in mat:
                c = r[col]
                if c != 0:
                    r = [(r[j] - c * piv[j]) % 4 for j in range(M)]
                if any(r):
                    new_mat.append(r)
            mat = new_mat
            for prev in out:
                c = prev[col]
                if c != 0:
                    for j in range(M):
                        prev[j] = (prev[j] - c * piv[j]) % 4
            out.append(piv)
        elif two_rows:
            piv = mat.pop(two_rows[0])
            new_mat = []
            for r in mat:
                if r[col] == 2:
                    r = [(r[j] - piv[j]) % 4 for j in range(M)]
                if any(r):
                    new_mat.append(r)
            mat = new_mat
            for prev in out:
                if prev[col] >= 2:
                    for j in range(M):
                        prev[j] = (prev[j] - piv[j]) % 4
            out.append(piv)
            twice = [(2 * x) % 4 for x in piv]
            if any(twice):
                mat.append(twice)
    return tuple(tuple(r) for r in out)


def in_howell(v: tuple[int, ...], h: tuple[tuple[int, ...], ...], M: int) -> bool:
    cur = [x % 4 for x in v]
    piv_by_col: dict[int, tuple[int, ...]] = {}
    for r in h:
        for c in range(M):
            if r[c] != 0:
                piv_by_col[c] = r
                break
    for c in range(M):
        val = cur[c]
        if val == 0:
            continue
        piv = piv_by_col.get(c)
        if piv is None:
            return False
        if piv[c] == 1:
            for j in range(c, M):
                cur[j] = (cur[j] - val * piv[j]) % 4
        elif piv[c] == 2:
            if val != 2:
                return False
            for j in range(c, M):
                cur[j] = (cur[j] - piv[j]) % 4
        else:
            raise VerificationError(f"Invalid Howell pivot {piv[c]}")
    return all(x == 0 for x in cur)


def ann_z4(h: tuple[tuple[int, ...], ...], M: int) -> tuple[tuple[int, ...], ...]:
    if not h:
        return tuple(tuple(1 if i == j else 0 for j in range(M)) for i in range(M))
    piv_by_col: dict[int, tuple[int, ...]] = {}
    for r in h:
        for c in range(M):
            if r[c] != 0:
                piv_by_col[c] = r
                break

    def solve_prefix(y: list[int], start_c: int) -> list[int]:
        for c in range(start_c, -1, -1):
            piv = piv_by_col.get(c)
            if piv is None:
                continue
            s = sum(piv[j] * y[j] for j in range(c + 1, M)) % 4
            if piv[c] == 1:
                y[c] = (-s) % 4
            else:
                require(piv[c] == 2 and s % 2 == 0, f"Invalid order-2 back-solve at col {c}")
                y[c] = ((-s) % 4) // 2
        return y

    gens: list[tuple[int, ...]] = []
    for k in range(M - 1, -1, -1):
        piv = piv_by_col.get(k)
        if piv is None:
            y = [0] * M
            y[k] = 1
            gens.append(tuple(solve_prefix(y, k - 1)))
        elif piv[k] == 2:
            y = [0] * M
            y[k] = 2
            gens.append(tuple(solve_prefix(y, k - 1)))
    return howell_z4(gens, M)


def meet_z4(h1: tuple[tuple[int, ...], ...], h2: tuple[tuple[int, ...], ...], M: int) -> tuple[tuple[int, ...], ...]:
    if not h1 or not h2:
        return ()
    return ann_z4(howell_z4(ann_z4(h1, M) + ann_z4(h2, M), M), M)


E_A = (1, 0, 0, 0, 0)
E_B = (0, 1, 0, 0, 0)
E_C = (0, 0, 1, 0, 0)
E_D = (0, 0, 0, 1, 0)
E_T = (0, 0, 0, 0, 1)


def lin5(*terms: tuple[int, tuple[int, ...]]) -> tuple[int, ...]:
    out = [0] * 5
    for c, v in terms:
        for j in range(5):
            out[j] = (out[j] + c * v[j]) % 4
    return tuple(out)


Q7_PAIRS = [
    (E_A, E_B),
    (E_A, E_C),
    (E_D, E_B),
    (E_D, E_C),
    (lin5((1, E_A), (1, E_T)), lin5((1, E_B), (3, E_T))),
    (lin5((1, E_A), (1, E_T)), E_C),
    (E_D, lin5((1, E_B), (3, E_T))),
]
SEC_RULES_5 = [(lin5((2, xk)), xk) for xk, _ in Q7_PAIRS] + [(lin5((2, yk)), yk) for _, yk in Q7_PAIRS]
SHEARED_SEC_RULES_5 = [(lin5((2, uk)), uk) for uk, _ in Q7_PAIRS] + [
    (lin5((2, lin5((1, uk), (1, vk)))), lin5((1, uk), (1, vk))) for uk, vk in Q7_PAIRS
]


def make_cl5(rules: list[tuple[tuple[int, ...], tuple[int, ...]]]):
    cache: dict[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]] = {}

    def cl5(rows) -> tuple[tuple[int, ...], ...]:
        h0 = howell_z4([tuple(r) for r in rows], 5)
        res = cache.get(h0)
        if res is not None:
            return res
        cur = h0
        while True:
            added = [v for v2, v in rules if in_howell(v2, cur, 5) and not in_howell(v, cur, 5)]
            if not added:
                cache[h0] = cur
                cache[cur] = cur
                return cur
            cur = howell_z4(list(cur) + added, 5)

    return cl5


def phi_step2(v: tuple[int, ...]) -> tuple[int, ...]:
    w0, w1, w2, w3, w4 = v
    return (w0, w1, w2, w3, (w0 - w1 - w4) % 4)


def phi_swap_bc(v: tuple[int, ...]) -> tuple[int, ...]:
    w0, w1, w2, w3, w4 = v
    if w4 != 0:
        raise VerificationError("phi_swap_bc requires t-coord == 0")
    return (w0, w2, w1, w3, 0)


def phi_swap_ad(v: tuple[int, ...]) -> tuple[int, ...]:
    w0, w1, w2, w3, w4 = v
    if w4 != 0:
        raise VerificationError("phi_swap_ad requires t-coord == 0")
    return (w3, w1, w2, w0, 0)


# ---------------------------------------------------------------------------
# Suite 1: Partial-Section Capacity Verification of Q7 8/3 & Sheared Q7 66/19, 33/4
# ---------------------------------------------------------------------------

def verify_q7_k2_partial_section_cert(cert: dict) -> tuple[F, F]:
    """Verify `cert_q7_k2_8_3.json` for ANY partial parity section S <= (Z/4Z)^N of size M.
    Returns (coeff_logM, coeff_N) such that log_2 E_2(S) <= coeff_logM * log_2 M + coeff_N * N.
    Every CAP flat must either be generated by k_s section singletons (giving <= k_s log_2 M)
    or lie inside the 2-torsion subgroup of rank rk (giving <= rk * N)."""
    cl5 = make_cl5(SEC_RULES_5)
    scale_den = 12

    def as_flat(raw) -> tuple[tuple[int, ...], ...]:
        t = tuple(tuple(int(x) for x in r) for r in raw)
        if cl5(t) != t:
            raise VerificationError(f"Submodule {t} is not closed Howell normal form")
        return t

    section_singletons = {cl5([xk]) for xk, _ in Q7_PAIRS} | {cl5([yk]) for _, yk in Q7_PAIRS}
    two_vecs = [tuple(2 * b for b in bits) for bits in itertools.product((0, 1), repeat=5) if any(bits)]
    two_torsion_rk: dict[tuple[tuple[int, ...], ...], int] = {}
    for rk in (1, 2, 3):
        for comb in itertools.combinations(two_vecs, rk):
            cf = cl5(list(comb))
            two_torsion_rk[cf] = min(two_torsion_rk.get(cf, 99), rk)

    def classify_partial_cap(h: tuple[tuple[int, ...], ...], claimed_c: int) -> tuple[int, int]:
        """Return (a_M, a_N) so H(h) <= a_M * log_2 M + a_N * N, verifying a_M + a_N <= claimed_c."""
        contained_secs = [s for s in section_singletons if all(in_howell(r, h, 5) for r in s)]
        for k_s in (1, 2, 3, 4):
            for comb_s in itertools.combinations(contained_secs, k_s):
                if cl5([r for s in comb_s for r in s]) == h:
                    require(k_s <= claimed_c, f"Section cap {k_s} > claimed {claimed_c} on {h}")
                    return (k_s, 0)
        if h in two_torsion_rk:
            rk = two_torsion_rk[h]
            require(rk <= claimed_c, f"2-torsion cap {rk} > claimed {claimed_c} on {h}")
            return (0, rk)
        raise VerificationError(f"CAP flat {h} is neither section-generated nor 2-torsion")

    acc: dict[tuple[tuple[int, ...], ...], F] = {}
    coeff_logM = F(0)
    coeff_N = F(0)
    den = F(scale_den)

    for w_int, m in cert["ineqs"]:
        if type(w_int) is not int or w_int <= 0:
            raise VerificationError(f"Inequality weight must be positive int, got {w_int}")
        w = F(w_int) / den
        kind = m[0]
        if kind == "CAP":
            h = as_flat(m[1])
            c_val = int(m[2])
            a_M, a_N = classify_partial_cap(h, c_val)
            acc[h] = acc.get(h, F(0)) + w
            coeff_logM += w * F(a_M)
            coeff_N += w * F(a_N)
        elif kind == "SUB":
            hi, hj, hjn, hmt = as_flat(m[1]), as_flat(m[2]), as_flat(m[3]), as_flat(m[4])
            if cl5(hi + hj) != hjn:
                raise VerificationError(f"Invalid join in SUB: {hi} v {hj} != {hjn}")
            if not all(in_howell(r, meet_z4(hi, hj, 5), 5) for r in hmt):
                raise VerificationError(f"Invalid meet in SUB: {hmt} not subset {hi} ^ {hj}")
            acc[hjn] = acc.get(hjn, F(0)) + w
            acc[hmt] = acc.get(hmt, F(0)) + w
            acc[hi] = acc.get(hi, F(0)) - w
            acc[hj] = acc.get(hj, F(0)) - w
        else:
            raise VerificationError(f"Unexpected inequality tag in k=2 cert: {kind}")

    for w_int, m in cert["eqs"]:
        if type(w_int) is not int or w_int == 0:
            raise VerificationError(f"Invalid equality weight: {w_int}")
        w = F(w_int) / den
        kind = m[0]
        if kind == "CI1":
            acc[cl5([E_A, E_B])] = acc.get(cl5([E_A, E_B]), F(0)) + 2 * w
            acc[cl5([E_A, E_B, E_C])] = acc.get(cl5([E_A, E_B, E_C]), F(0)) - w
            acc[cl5([E_A])] = acc.get(cl5([E_A]), F(0)) - w
        elif kind == "CI2":
            acc[cl5([E_A, E_B, E_C])] = acc.get(cl5([E_A, E_B, E_C]), F(0)) + 2 * w
            acc[cl5([E_A, E_B, E_C, E_D])] = acc.get(cl5([E_A, E_B, E_C, E_D]), F(0)) - w
            acc[cl5([E_B, E_C])] = acc.get(cl5([E_B, E_C]), F(0)) - w
        elif kind == "CI3":
            acc[cl5([E_A, E_B, E_C, E_D])] = acc.get(cl5([E_A, E_B, E_C, E_D]), F(0)) + 2 * w
            acc[cl5([E_A, E_B, E_C, E_D, E_T])] = acc.get(cl5([E_A, E_B, E_C, E_D, E_T]), F(0)) - w
            acc[cl5([lin5((1, E_A), (1, E_B)), E_C, E_D])] = acc.get(
                cl5([lin5((1, E_A), (1, E_B)), E_C, E_D]), F(0)
            ) - w
        elif kind == "SYM_STEP2":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            require(cl5([phi_step2(r) for r in h]) == h2, "Invalid SYM_STEP2")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        elif kind == "SYM_BC":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            require(cl5([phi_swap_bc(r) for r in h]) == h2, "Invalid SYM_BC")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        elif kind == "SYM_AD":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            require(cl5([phi_swap_ad(r) for r in h]) == h2, "Invalid SYM_AD")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        else:
            raise VerificationError(f"Unexpected equality tag in k=2 cert: {kind}")

    h_ab = cl5([E_A, E_B])
    h_apb = cl5([lin5((1, E_A), (1, E_B))])
    acc[h_ab] = acc.get(h_ab, F(0)) - F(2)
    acc[h_apb] = acc.get(h_apb, F(0)) + F(1)
    acc.pop((), None)
    nonzero = {h: v for h, v in acc.items() if v != 0}
    require(not nonzero, f"k=2 certificate failed to telescope; {len(nonzero)} residual terms")
    require(coeff_logM == F(5, 2) and coeff_N == F(1, 6), f"Expected (5/2, 1/6), got {(coeff_logM, coeff_N)}")
    return coeff_logM, coeff_N


def verify_sheared_q7_partial_section_cert(
    cert: dict, target_k: int, scale_den: int, expected_coeff_M: F
) -> tuple[F, F]:
    """Verify a sheared Q7 certificate (`k = 3 -> 66/19` or `k = 8 -> 33/4`) for ANY partial
    parity section S <= (Z/4Z)^N of size M. Enforces ZERO 2-torsion CAP rows (ambient-N free),
    proving target_k * H(U, V) - (target_k - 1) * H(V) <= expected_coeff_M * log_2 M."""
    require(cert.get("coordinate_mode") == "sheared_u_upv", "Expected coordinate_mode == 'sheared_u_upv'")
    require(cert.get("scale") == scale_den, f"Expected scale {scale_den}, got {cert.get('scale')}")
    require(cert.get("target_k") == target_k, f"Expected target_k {target_k}, got {cert.get('target_k')}")
    cl5_sh = make_cl5(SHEARED_SEC_RULES_5)

    for idx_p, (uk, vk) in enumerate(Q7_PAIRS):
        require(cl5_sh([lin5((1, uk), (3, vk))]) == cl5_sh([uk, vk]), f"Sheared pair {idx_p} diff closure failed")
        require(cl5_sh([uk, lin5((2, vk))]) == cl5_sh([uk, vk]), f"Sheared pair {idx_p} <U,2V> closure failed")

    def as_flat(raw) -> tuple[tuple[int, ...], ...]:
        t = tuple(tuple(int(x) for x in r) for r in raw)
        if cl5_sh(t) != t:
            raise VerificationError(f"Sheared submodule {t} is not closed Howell normal form")
        return t

    sheared_section_singletons = {cl5_sh([uk]) for uk, _ in Q7_PAIRS} | {
        cl5_sh([lin5((1, uk), (1, vk))]) for uk, vk in Q7_PAIRS
    }
    require(cl5_sh([E_B]) not in sheared_section_singletons, "Difference V must not be a section singleton")

    def classify_sheared_cap(h: tuple[tuple[int, ...], ...], claimed_c: int) -> tuple[int, int]:
        contained_secs = [s for s in sheared_section_singletons if all(in_howell(r, h, 5) for r in s)]
        for k_s in (1, 2, 3, 4):
            for comb_s in itertools.combinations(contained_secs, k_s):
                if cl5_sh([r for s in comb_s for r in s]) == h:
                    require(k_s <= claimed_c, f"Sheared section cap {k_s} > claimed {claimed_c} on {h}")
                    return (k_s, 0)
        raise VerificationError(f"Non-section CAP flat {h} breaks ambient-N independence")

    acc: dict[tuple[tuple[int, ...], ...], F] = {}
    coeff_logM = F(0)
    coeff_N = F(0)
    den = F(scale_den)

    for w_int, m in cert["ineqs"]:
        if type(w_int) is not int or w_int <= 0:
            raise VerificationError(f"Inequality weight must be positive int, got {w_int}")
        w = F(w_int) / den
        kind = m[0]
        if kind == "CAP":
            h = as_flat(m[1])
            c_val = int(m[2])
            a_M, a_N = classify_sheared_cap(h, c_val)
            acc[h] = acc.get(h, F(0)) + w
            coeff_logM += w * F(a_M)
            coeff_N += w * F(a_N)
        elif kind == "SUB":
            hi, hj, hjn, hmt = as_flat(m[1]), as_flat(m[2]), as_flat(m[3]), as_flat(m[4])
            if cl5_sh(hi + hj) != hjn:
                raise VerificationError("Invalid join in sheared SUB")
            if not all(in_howell(r, meet_z4(hi, hj, 5), 5) for r in hmt):
                raise VerificationError("Invalid meet in sheared SUB")
            acc[hjn] = acc.get(hjn, F(0)) + w
            acc[hmt] = acc.get(hmt, F(0)) + w
            acc[hi] = acc.get(hi, F(0)) - w
            acc[hj] = acc.get(hj, F(0)) - w
        elif kind == "MONO":
            h1, h2 = as_flat(m[1]), as_flat(m[2])
            if not all(in_howell(r, h2, 5) for r in h1):
                raise VerificationError("Invalid sheared MONO")
            acc[h1] = acc.get(h1, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        else:
            raise VerificationError(f"Unexpected inequality tag in sheared cert: {kind}")

    for w_int, m in cert["eqs"]:
        if type(w_int) is not int or w_int == 0:
            raise VerificationError(f"Invalid equality weight: {w_int}")
        w = F(w_int) / den
        kind = m[0]
        if kind == "CI1":
            acc[cl5_sh([E_A, E_B])] = acc.get(cl5_sh([E_A, E_B]), F(0)) + 2 * w
            acc[cl5_sh([E_A, E_B, E_C])] = acc.get(cl5_sh([E_A, E_B, E_C]), F(0)) - w
            acc[cl5_sh([E_A])] = acc.get(cl5_sh([E_A]), F(0)) - w
        elif kind == "CI2":
            acc[cl5_sh([E_A, E_B, E_C])] = acc.get(cl5_sh([E_A, E_B, E_C]), F(0)) + 2 * w
            acc[cl5_sh([E_A, E_B, E_C, E_D])] = acc.get(cl5_sh([E_A, E_B, E_C, E_D]), F(0)) - w
            acc[cl5_sh([E_B, E_C])] = acc.get(cl5_sh([E_B, E_C]), F(0)) - w
        elif kind == "CI3":
            acc[cl5_sh([E_A, E_B, E_C, E_D])] = acc.get(cl5_sh([E_A, E_B, E_C, E_D]), F(0)) + 2 * w
            acc[cl5_sh([E_A, E_B, E_C, E_D, E_T])] = acc.get(cl5_sh([E_A, E_B, E_C, E_D, E_T]), F(0)) - w
            acc[cl5_sh([lin5((1, E_A), (1, E_B)), E_C, E_D])] = acc.get(
                cl5_sh([lin5((1, E_A), (1, E_B)), E_C, E_D]), F(0)
            ) - w
        elif kind == "SYM_STEP2":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            require(cl5_sh([phi_step2(r) for r in h]) == h2, "Invalid sheared SYM_STEP2")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        elif kind == "SYM_BC":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            require(cl5_sh([phi_swap_bc(r) for r in h]) == h2, "Invalid sheared SYM_BC")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        elif kind == "SYM_AD":
            h, h2 = as_flat(m[1]), as_flat(m[2])
            require(cl5_sh([phi_swap_ad(r) for r in h]) == h2, "Invalid sheared SYM_AD")
            acc[h] = acc.get(h, F(0)) + w
            acc[h2] = acc.get(h2, F(0)) - w
        else:
            raise VerificationError(f"Unexpected equality tag in sheared cert: {kind}")

    h_uv = cl5_sh([E_A, E_B])
    h_v = cl5_sh([E_B])
    acc[h_uv] = acc.get(h_uv, F(0)) - F(target_k)
    acc[h_v] = acc.get(h_v, F(0)) + F(target_k - 1)
    acc.pop((), None)
    nonzero = {h: v for h, v in acc.items() if v != 0}
    require(not nonzero, f"Sheared k={target_k} cert failed to telescope; {len(nonzero)} residual terms")
    require(
        coeff_logM == expected_coeff_M and coeff_N == F(0),
        f"Expected ({expected_coeff_M}, 0), got {(coeff_logM, coeff_N)}",
    )
    return coeff_logM, coeff_N


def verify_sheared_q7_k3_partial_section_cert(cert: dict) -> tuple[F, F]:
    return verify_sheared_q7_partial_section_cert(cert, target_k=3, scale_den=19, expected_coeff_M=F(66, 19))


def verify_sheared_q7_k8_partial_section_cert(cert: dict) -> tuple[F, F]:
    return verify_sheared_q7_partial_section_cert(cert, target_k=8, scale_den=8, expected_coeff_M=F(33, 4))


# ---------------------------------------------------------------------------
# Suite 2: Crossover, Saving & Grenfell Comparison
# ---------------------------------------------------------------------------

def verify_crossover_and_grenfell_comparison(
    c_e2_M: F, c_e2_N: F, c_e3_M: F, claimed_crossover: F = F(38, 27)
) -> dict[str, F]:
    """Verify exact rational arithmetic for N = 2n:
      - E_2(S) <= M^(5/2) 2^(n/3) and E_2(S) <= M^(52/19) (via CS from E_3 <= M^(66/19))
      - Crossover log_2 M / n = 38/27
      - Saving at log_2 M = (3/2) n is (5/12) n bits vs Grenfell 0 bits
      - Above-threshold slope 1/2 > gamma_Liao = 24891 / 729773
    """
    c_e2_n = 2 * c_e2_N  # N = 2n -> 1/3
    require(c_e2_n == F(1, 3), f"Expected n-exponent 1/3, got {c_e2_n}")
    c_e2_cs = F(1) + c_e3_M / F(2)
    require(c_e2_cs == F(52, 19), f"Expected CS E_2 exponent 52/19, got {c_e2_cs}")

    # Solve c_e2_M * x + c_e2_n == c_e2_cs * x  =>  x = c_e2_n / (c_e2_cs - c_e2_M)
    crossover = c_e2_n / (c_e2_cs - c_e2_M)
    require(crossover == claimed_crossover, f"Crossover {crossover} != claimed {claimed_crossover}")

    # Saving relative to M^3 at x = log_2 M / n:
    #   s_q7(x) = (3 - c_e2_M) * x - c_e2_n = (1/2) x - 1/3
    #   s_cs(x) = (3 - c_e2_cs) * x = (5/19) x
    saving_at_3_2 = (F(3) - c_e2_M) * F(3, 2) - c_e2_n
    require(saving_at_3_2 == F(5, 12), f"Expected saving 5/12 at 3n/2, got {saving_at_3_2}")
    saving_cs_at_crossover = (F(3) - c_e2_cs) * crossover
    saving_q7_at_crossover = (F(3) - c_e2_M) * crossover - c_e2_n
    require(saving_cs_at_crossover == saving_q7_at_crossover == F(10, 27), "Crossover saving mismatch")

    # Grenfell 2701.00558v1 Corollary 6 (Liao): a = 24891 / 352441, gamma = a / (2 + a) = 24891 / 729773
    a_liao = F(24891, 352441)
    gamma_liao = a_liao / (F(2) + a_liao)
    require(gamma_liao == F(24891, 729773), f"Grenfell gamma mismatch: {gamma_liao}")
    slope_q7 = F(3) - c_e2_M
    require(slope_q7 == F(1, 2) and slope_q7 > gamma_liao, "Slope domination failed")

    # Full-section check x = 2: 5/2 * 2 + 1/3 = 16/3 = (8/3) * 2
    full_sec = c_e2_M * F(2) + c_e2_n
    require(full_sec == F(16, 3), f"Full-section exponent {full_sec} != 16/3")
    return {
        "crossover": crossover,
        "saving_at_3_2": saving_at_3_2,
        "gamma_liao": gamma_liao,
        "cs_exponent": c_e2_cs,
    }


# ---------------------------------------------------------------------------
# Suite 3: Disjoint-Mask Window, Pigeonhole Sharpness & Boolean-Ring Recovery
# ---------------------------------------------------------------------------

def ceil_log2(x: int) -> int:
    return (x - 1).bit_length()


def bit_masks(d: int) -> list[frozenset[int]]:
    k = ceil_log2(d + 1)
    return [frozenset(j for j in range(1, d + 1) if (j >> r) & 1) for r in range(k)]


def check_disjoint_mask_window(d_list: list[int]) -> int:
    """Verify that for every d in d_list, the top two binary bit masks are nonempty and disjoint,
    and that symmetric difference + intersection generate every singleton {j} (1 <= j <= d)."""
    checked = 0
    for d in d_list:
        require(d >= 2, f"Expected d >= 2, got {d}")
        k = ceil_log2(d + 1)
        masks = bit_masks(d)
        B_hi, B_lo = masks[k - 1], masks[k - 2]
        require(len(B_hi) > 0 and len(B_lo) > 0, f"Empty top mask at d={d}")
        require(len(B_hi & B_lo) == 0, f"Top two masks overlap at d={d}: {B_hi & B_lo}")
        # Constructive boolean-ring recovery of every singleton {j} from masks via only & and ^:
        # Step 1: intersect masks containing j -> I_j = intersection_{r: j in B_r} B_r
        # Step 2: for every r with j not in B_r, replace I_j <- I_j ^ (I_j & B_r)
        if d <= 64:
            for j in range(1, d + 1):
                pos_masks = [masks[r] for r in range(k) if j in masks[r]]
                require(len(pos_masks) >= 1, f"Label {j} uncovered")
                cur = pos_masks[0]
                for pm in pos_masks[1:]:
                    cur = cur & pm
                for r in range(k):
                    if j not in masks[r]:
                        cur = cur ^ (cur & masks[r])
                require(cur == frozenset({j}), f"Boolean-ring recovery failed for j={j}, d={d}: got {cur}")
        checked += 1
    return checked


def verify_mask_window_and_pigeonhole() -> tuple[int, int]:
    in_window = [
        d for d in range(2, 513)
        if (1 << (ceil_log2(d + 1) - 1)) <= d <= 3 * (1 << (ceil_log2(d + 1) - 2)) - 1
    ]
    outside_window = [d for d in range(2, 513) if d not in set(in_window)]
    checked = check_disjoint_mask_window(in_window)
    # Confirm first few covered dimensions are exactly 2, 4, 5, 8, 9, 10, 11
    require(in_window[:7] == [2, 4, 5, 8, 9, 10, 11], f"Unexpected first covered dims: {in_window[:7]}")
    # Confirm pigeonhole: for k = 2, 3, 4, maximum count of nonzero k-bit words avoiding (1,1) on any pair is 3*2^(k-2)-1
    for k in (2, 3, 4):
        cap = 3 * (1 << (k - 2)) - 1
        words = [w for w in range(1, 1 << k) if not ((w & 1) and (w & 2))]
        require(len(words) == cap, f"Pigeonhole count mismatch at k={k}")
        # Check that d = cap + 1 fails top-two disjointness
        m_fail = bit_masks(cap + 1)
        require(len(m_fail[k - 1] & m_fail[k - 2]) > 0, f"Expected overlap at d={cap + 1}")
    return checked, len(outside_window)


# ---------------------------------------------------------------------------
# Suite 4: Finite Partial Parity Sections & Exact Cube Counting
# ---------------------------------------------------------------------------

def energy_k(S: list[tuple[int, ...]], N: int, k: int) -> int:
    counts: dict[tuple[int, ...], int] = {}
    for x in S:
        for y in S:
            d = tuple((x[i] - y[i]) % 4 for i in range(N))
            counts[d] = counts.get(d, 0) + 1
    return sum(v ** k for v in counts.values())


def verify_exact_cube_reconstruction(S: list[tuple[int, ...]], N: int, d: int) -> tuple[int, int]:
    """Enumerate all ordered affine d-cubes in S <= (Z/4Z)^N (with repetitions),
    verify parity injectivity on S, verify constructive boolean-ring recovery from
    (w(empty), w(B_0), ..., w(B_{k-1})), and verify C_d(S) <= M^(k-2) E_2(S)."""
    S_set = set(S)
    M = len(S_set)
    # Parity lookup map: mod-2 residue -> unique lift in S
    by_par: dict[tuple[int, ...], tuple[int, ...]] = {}
    for x in S_set:
        p = tuple(c % 2 for c in x)
        require(p not in by_par, f"Set S is not a partial parity section: duplicate parity {p}")
        by_par[p] = x

    k = ceil_log2(d + 1)
    masks = bit_masks(d)
    B_hi, B_lo = masks[k - 1], masks[k - 2]
    require(len(B_hi & B_lo) == 0, f"Top two masks must be disjoint for d={d}")

    # Valid step vectors v = y - x0 for x0, y in S
    steps_by_base: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for x0 in S_set:
        steps_by_base[x0] = [tuple((y[i] - x0[i]) % 4 for i in range(N)) for y in S_set]

    def add_v(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((a[i] + b[i]) % 4 for i in range(N))

    def sub_v(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((a[i] - b[i]) % 4 for i in range(N))

    def reconstruct_tuple(w0: tuple[int, ...], w_masks: list[tuple[int, ...]]) -> tuple[tuple[int, ...], ...]:
        def symm_diff_val(wB: tuple[int, ...], wD: tuple[int, ...]) -> tuple[int, ...]:
            p = tuple((wB[i] + wD[i] + w0[i]) % 2 for i in range(N))
            return by_par[p]

        def inter_val(wB: tuple[int, ...], wD: tuple[int, ...]) -> tuple[int, ...]:
            wSD = symm_diff_val(wB, wD)
            twice = tuple((wB[i] + wD[i] - wSD[i] + w0[i]) % 4 for i in range(N))
            require(all(t % 2 == 0 for t in twice), "Doubled intersection is not even mod 4")
            p = tuple((t // 2) % 2 for t in twice)
            return by_par[p]

        vs: list[tuple[int, ...]] = []
        for j in range(1, d + 1):
            pos_idx = [r for r in range(k) if j in masks[r]]
            cur_w = w_masks[pos_idx[0]]
            for r in pos_idx[1:]:
                cur_w = inter_val(cur_w, w_masks[r])
            for r in range(k):
                if j not in masks[r]:
                    cur_w = symm_diff_val(cur_w, inter_val(cur_w, w_masks[r]))
            vs.append(sub_v(cur_w, w0))
        return (w0,) + tuple(vs)

    # Enumerate valid ordered d-cubes by incremental subset-sum pruning
    seen_codes: set[tuple[tuple[int, ...], ...]] = set()
    cube_count = 0

    for x0 in S_set:
        # Recursively choose v_1, ..., v_d maintaining all partial sums in S_set
        def dfs(idx: int, chosen: list[tuple[int, ...]], sums: list[tuple[int, ...]]) -> None:
            nonlocal cube_count
            if idx == d:
                cube_count += 1
                # Compute mask values w(B_0), ..., w(B_{k-1}) and verify reconstruction + parallelogram
                w_masks: list[tuple[int, ...]] = []
                for r in range(k):
                    acc_v = x0
                    for j in masks[r]:
                        acc_v = add_v(acc_v, chosen[j - 1])
                    w_masks.append(acc_v)
                w_union = x0
                for j in (B_hi | B_lo):
                    w_union = add_v(w_union, chosen[j - 1])
                # Parallelogram check in (Z/4Z)^N
                require(
                    add_v(w_masks[k - 1], w_masks[k - 2]) == add_v(w_union, x0),
                    "Disjoint-mask parallelogram identity failed",
                )
                code = (x0,) + tuple(w_masks)
                require(code not in seen_codes, "Mask map failed injectivity")
                seen_codes.add(code)
                rec = reconstruct_tuple(x0, w_masks)
                require(rec == (x0,) + tuple(chosen), f"Reconstruction mismatch: {rec} != {(x0,) + tuple(chosen)}")
                return
            for v in steps_by_base[x0]:
                new_sums = [add_v(s, v) for s in sums]
                if all(ns in S_set for ns in new_sums):
                    chosen.append(v)
                    dfs(idx + 1, chosen, sums + new_sums)
                    chosen.pop()

        dfs(0, [], [x0])

    e2 = energy_k(S, N, 2)
    if d == 2:
        require(cube_count == e2, f"C_2(S) = {cube_count} != E_2(S) = {e2}")
    require(cube_count <= (M ** (k - 2)) * e2, f"C_{d}(S) = {cube_count} > M^(k-2) E_2(S)")
    return cube_count, e2


def verify_finite_partial_sections() -> tuple[int, int, dict[int, int]]:
    # Exhaustive over all nonempty partial sections in (Z/4Z)^1 and (Z/4Z)^2
    # Each parity class has 3 choices: absent, lift 0, lift 1 (or 2^N lifts).
    # For N=1: 2 parity classes, each choice in {None, 0, 1} -> 3^2 - 1 = 8 nonempty sets.
    # For N=2: 4 parity classes, each choice in {None, 0, 1, 2, 3} -> 5^4 - 1 = 624 nonempty sets.
    counts = {}
    for N in (1, 2):
        parities = list(itertools.product((0, 1), repeat=N))
        lifts_per_par = [
            [None] + [tuple(p[i] + 2 * c[i] for i in range(N)) for c in itertools.product((0, 1), repeat=N)]
            for p in parities
        ]
        n_sets = 0
        for choice in itertools.product(*lifts_per_par):
            S = [pt for pt in choice if pt is not None]
            if not S:
                continue
            n_sets += 1
            M = len(S)
            e2 = energy_k(S, N, 2)
            e3 = energy_k(S, N, 3)
            # Zero-float cleared-exponent inequalities:
            # E_2 <= M^(5/2) 2^(N/6)  <=>  E_2^6 <= M^15 * 2^N
            require(e2 ** 6 <= (M ** 15) * (1 << N), f"E_2 Q7 bound failed for N={N}, S={S}")
            # E_2 <= M^(52/19)  <=>  E_2^19 <= M^52
            require(e2 ** 19 <= M ** 52, f"E_2 CS bound failed for N={N}, S={S}")
            # E_3 <= M^(66/19)  <=>  E_3^19 <= M^66
            require(e3 ** 19 <= M ** 66, f"E_3 sheared bound failed for N={N}, S={S}")
        counts[N] = n_sets
    require(counts[1] == 8 and counts[2] == 624, f"Unexpected exhaustive set counts: {counts}")

    # Concrete cube-injection & reconstruction tests for d = 2, 4, 5 on nontrivial partial sections
    sample_sections = [
        (2, [(0, 0), (1, 2), (2, 1), (3, 3)]),   # full non-linear section in (Z/4Z)^2
        (2, [(0, 0), (1, 0), (0, 3)]),           # 3-element partial section in (Z/4Z)^2
        (3, [(0, 0, 0), (1, 0, 2), (0, 1, 0), (1, 1, 2), (2, 0, 1)]),  # 5-element partial section in (Z/4Z)^3
    ]
    cube_summary: dict[int, int] = {}
    for d in (2, 4, 5):
        total_cubes = 0
        for N, S in sample_sections:
            c_cnt, _ = verify_exact_cube_reconstruction(S, N, d)
            total_cubes += c_cnt
        cube_summary[d] = total_cubes
    return counts[1], counts[2], cube_summary


# ---------------------------------------------------------------------------
# Suite 5: Exact Boolean-Cube Endpoint Obstruction
# ---------------------------------------------------------------------------

def count_bool_cubes_bruteforce(m: int, d: int) -> int:
    """Exact brute-force count of ordered affine d-cubes in {0, 1}^m <= (Z/4Z)^m."""
    S_set = set(itertools.product((0, 1), repeat=m))
    steps_by_base = {
        x0: [tuple((y[i] - x0[i]) % 4 for i in range(m)) for y in S_set]
        for x0 in S_set
    }
    total = 0
    for x0 in S_set:
        def dfs(idx: int, sums: list[tuple[int, ...]]) -> None:
            nonlocal total
            if idx == d:
                total += 1
                return
            for v in steps_by_base[x0]:
                ns = [tuple((s[i] + v[i]) % 4 for i in range(m)) for s in sums]
                if all(pt in S_set for pt in ns):
                    dfs(idx + 1, sums + ns)
        dfs(0, [x0])
    return total


def verify_boolean_cube_endpoint(expected_c3_m2: int = 64) -> dict[str, int]:
    for d in range(1, 7):
        c1 = count_bool_cubes_bruteforce(1, d)
        require(c1 == 2 * (d + 1), f"C_{d}({{0,1}}) = {c1} != {2 * (d + 1)}")
    for d in (1, 2, 3, 4):
        c2 = count_bool_cubes_bruteforce(2, d)
        expected = (2 * (d + 1)) ** 2
        require(c2 == expected, f"C_{d}({{0,1}}^2) = {c2} != {expected}")
        if d == 3:
            require(c2 == expected_c3_m2 and c2 == (2 ** 2) ** 3, f"Endpoint C_3({{0,1}}^2) mismatch: {c2}")
    # Check exact endpoint exponent identity for k = 1..10: [2((2^k - 1) + 1)]^m = (2^m)^(k+1)
    for k in range(1, 11):
        d = (1 << k) - 1
        require(2 * (d + 1) == (1 << (k + 1)), f"Endpoint formula failed at k={k}")
    return {"C3_bool2": expected_c3_m2, "C2_bool2": 36, "C4_bool2": 100}


# ---------------------------------------------------------------------------
# Suite 6 (v2): All-Non-Endpoint Dichotomy (Slice+Vertex, Recurrences, 6-Cubes, Non-Degenerate)
# ---------------------------------------------------------------------------

def verify_moment_recurrences(claimed_eps3: F = F(71, 11072)) -> dict[str, F]:
    """Exact rational verification of both moment-boosting recurrences (§5.3 via 6J and §5.4 via 4J)
    and all 64 scalar (Z/4Z)^3 functional dependencies for the elementary §5.4 proof."""
    p, q = F(8), F(1, 4)
    eps2 = F(5, 19)
    eps3 = F(0)
    eps4 = F(0)
    for j in range(40):
        require(p == 9 * F(11, 7) ** j - 1 and q == F(1, 4) * F(11, 14) ** j, f"Closed form mismatch at j={j}")
        if j == 0:
            require(p > 4 - eps2 and F(0) <= q < eps2, "Lemma 5.1 hypotheses failed at k=3, j=0")
            require((eps2 - q) / (p - 3 + eps2) == F(1, 400), "One-shot C_6 saving != 1/400")
        if j == 1:
            require(p > 4 - eps2 and F(0) <= q < eps2, "Lemma 5.1 hypotheses failed at k=3, j=1")
            eps3 = (eps2 - q) / (p - 3 + eps2)
            require(eps3 == claimed_eps3, f"Boosted eps3 {eps3} != claimed {claimed_eps3}")
            require(4 - eps3 == F(44217, 11072), "C_6 exponent != 44217/11072")
        if j == 17:
            require(p > 5 - eps3 and F(0) <= q < eps3, "Lemma 5.1 hypotheses failed at k=4, j=17")
            eps4 = (eps3 - q) / (p - 4 + eps3)
            require(eps4 > F(1, 10_000_000), f"eps4 {eps4} <= 10^-7")
        v = (11 * q, 11 * p, F(40), 11 * p - 16)
        require(v[3] >= 0, f"11p - 16 < 0 at j={j}")
        p_next, q_next = (11 * p + 4) / 7, 11 * q / 14
        require(14 * q_next == v[0] and 14 * p_next == v[2] + 2 * v[3] and 14 * p_next >= v[1], "6J step algebra failed")
        p, q = p_next, q_next

    # Elementary certificate-free §5.4 recurrence: p' = (8p+2)/5, q' = 4q/5 from (2, 3/4), eps_2 = 1/4
    pe, qe = F(2), F(3, 4)
    for _ in range(7):
        require(4 * pe - 8 >= 0 and 18 + 2 * (4 * pe - 8) == 8 * pe + 2, "4J step algebra failed")
        pe, qe = (8 * pe + 2) / 5, 4 * qe / 5
    require((pe, qe) == (F(5540322, 78125), F(12288, 78125)), "7-step elementary (p,q) mismatch")
    require(pe > 4 - F(1, 4) and F(0) <= qe < F(1, 4), "Elementary Lemma 5.1 hypotheses failed")
    eps3_elem = (F(1, 4) - qe) / (pe - 3 + F(1, 4))
    require(eps3_elem == F(28973, 21301913), f"Elementary eps3 mismatch: {eps3_elem}")

    # All 64 scalar (Z/4Z)^3 cases for the §5.4 list inequalities
    joint: list[dict[tuple, tuple]] = [{}, {}, {}]
    shared: list[dict[tuple, int]] = [{}, {}, {}]
    recovery: list[dict[tuple, int]] = [{}, {}]

    def remember(d: dict, k, val) -> None:
        if k in d:
            require(d[k] == val, f"Functional dependency failed for key {k}")
        else:
            d[k] = val

    for x, y, z in itertools.product(range(4), repeat=3):
        w = (-x + y + z) % 4
        u = (x - z) % 4
        v_s = (y + z) % 4
        t = (u - v_s) % 4
        require(t == (x - y + 2 * z) % 4, "Scalar Z = U - V identity failed")
        for idx, (a_t, b_t, f_v) in enumerate(
            [((y, z), (x, w), v_s), ((x, z), (y, w), u), ((u, v_s), (z, w), t)]
        ):
            remember(joint[idx], (a_t, b_t), (x, y, z, w))
            remember(shared[idx], (0, a_t), f_v)
            remember(shared[idx], (1, b_t), f_v)
        remember(recovery[0], (x, t), (2 * y) % 4)
        remember(recovery[1], (x, t, y), (2 * z) % 4)

    return {"eps3": eps3, "eps4": eps4, "eps3_elem": eps3_elem}


def verify_slice_encode_decode_general(
    S: list[tuple[int, ...]],
    N: int,
    k: int,
    cube: tuple[tuple[int, ...], ...],
    drop_t_last: bool = False,
) -> None:
    """Verify the §5.1 slice-plus-vertex encoding & explicit recovery on a (2m-2)-cube (m = 2^(k-1))
    inside a partial parity section S <= (Z/4Z)^N."""
    m = 1 << (k - 1)
    d = 2 * m - 2
    require(len(cube) == d + 1, f"Expected base + {d} steps")
    S_set = set(S)
    by_par: dict[tuple[int, ...], tuple[int, ...]] = {}
    by_dbl: dict[tuple[int, ...], tuple[int, ...]] = {}
    for pt in S_set:
        p = tuple(c % 2 for c in pt)
        dbl = tuple((2 * c) % 4 for c in pt)
        require(p not in by_par and dbl not in by_dbl, "Set is not a partial parity section")
        by_par[p] = pt
        by_dbl[dbl] = pt

    def add_v(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((a[c] + b[c]) % 4 for c in range(N))

    def sub_v(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((a[c] - b[c]) % 4 for c in range(N))

    b = cube[0]
    vs = cube[1:]  # 0-indexed: vs[j-1] is v_j
    z = vs[m - 2]  # v_{m-1}
    S_z = {pt for pt in S_set if add_v(pt, z) in S_set}
    # Grouped steps u_i = v_i + v_{i+m} for 1 <= i <= m - 2
    us = [add_v(vs[i - 1], vs[i + m - 1]) for i in range(1, m - 1)]
    # T = {m, ..., 2m - 2} (corrupted if drop_t_last=True for negative control)
    t_indices = list(range(m, 2 * m - 2)) if drop_t_last else list(range(m, 2 * m - 1))
    w_T = b
    for idx in t_indices:
        w_T = add_v(w_T, vs[idx - 1])
    require(b in S_z and w_T in S_z, "Base or w(T) not in slice S_z")
    # Verify ALL 2^(m-2) vertices of the grouped (m-2)-cube lie inside the slice S_z
    grouped_verts = [b]
    for u in us:
        grouped_verts.extend(add_v(pt, u) for pt in list(grouped_verts))
    for gv in grouped_verts:
        require(gv in S_z, "Grouped (m-2)-cube vertex not in slice S_z")

    # Recover v_{i+m} via intersection of {i, i+m} with T
    def unpack_inter(wB: tuple[int, ...], wD: tuple[int, ...]) -> tuple[int, ...]:
        par_sd = tuple((wB[c] + wD[c] + b[c]) % 2 for c in range(N))
        require(par_sd in by_par, "Symmetric difference parity missing from S")
        wSD = by_par[par_sd]
        twice_inter = tuple((wB[c] + wD[c] - wSD[c] + b[c]) % 4 for c in range(N))
        require(twice_inter in by_dbl, "Doubled intersection missing from S")
        return sub_v(by_dbl[twice_inter], b)

    rec_v = [None] * d
    rec_v[m - 2] = z
    sum_high = tuple(0 for _ in range(N))
    for i in range(1, m - 1):
        v_hi = unpack_inter(add_v(b, us[i - 1]), w_T)
        v_lo = sub_v(us[i - 1], v_hi)
        rec_v[i + m - 1] = v_hi
        rec_v[i - 1] = v_lo
        sum_high = add_v(sum_high, v_hi)
    rec_v[m - 1] = sub_v(sub_v(w_T, b), sum_high)
    require((b,) + tuple(rec_v) == cube, "Slice-plus-vertex recovery failed to reconstruct cube")


def build_nondegenerate_nonlinear_cube(d_dim: int) -> tuple[list[tuple[int, ...]], tuple[tuple[int, ...], ...]]:
    """Build a full parity section S <= (Z/4Z)^d_dim (M = 2^d_dim) and a genuinely non-degenerate
    ordered d_dim-cube (all d_dim steps nonzero, all 2^d_dim vertices distinct) with genuine
    degree-2 nonlinear carries via the mod-2-invertible bidiagonal basis v_j = e_j + e_{j+1}."""
    b0 = tuple(1 if j == 0 else 0 for j in range(d_dim))
    steps: list[tuple[int, ...]] = []
    for i in range(d_dim):
        vec = [0] * d_dim
        vec[i] = 1
        if i + 1 < d_dim:
            vec[i + 1] = 1
        steps.append(tuple(vec))
    # Generate all 2^d_dim cube vertices incrementally in O(2^d_dim)
    verts: list[tuple[int, ...]] = [b0]
    for step in steps:
        verts.extend(tuple((pt[c] + step[c]) % 4 for c in range(d_dim)) for pt in list(verts))
    require(len(set(verts)) == (1 << d_dim), f"Expected {1 << d_dim} distinct vertices for d={d_dim}")
    # Verify genuine nonlinear carry (degree >= 2 over F_2 in coordinate 1):
    # let f(p) = ((pt - p) / 2) mod 2; check f(p0) + f(p0^e0) + f(p0^e1) + f(p0^e0^e1) != 0 (mod 2)
    by_p = {tuple(c % 2 for c in pt): pt for pt in verts}
    require(len(by_p) == (1 << d_dim), f"Vertices do not form a full parity section at d={d_dim}")
    def carry_at(par: tuple[int, ...]) -> tuple[int, ...]:
        pt = by_p[par]
        return tuple(((pt[c] - par[c]) // 2) % 2 for c in range(d_dim))
    p0 = (0,) * d_dim
    e0 = tuple(1 if c == 0 else 0 for c in range(d_dim))
    e1 = tuple(1 if c == 1 else 0 for c in range(d_dim))
    e01 = tuple(1 if c in (0, 1) else 0 for c in range(d_dim))
    second_diff = tuple((carry_at(p0)[c] + carry_at(e0)[c] + carry_at(e1)[c] + carry_at(e01)[c]) % 2 for c in range(d_dim))
    require(any(second_diff), f"Carry map at d={d_dim} is affine (not genuinely nonlinear)")
    zero_vec = (0,) * d_dim
    require(all(step != zero_vec for step in steps), f"Zero direction found at d={d_dim}")
    return verts, (b0,) + tuple(steps)


def verify_exhaustive_6cubes_and_nondegenerate() -> dict[str, int]:
    """Exhaustive check across all 632 partial sections (N=1,2) of E_8^4 <= M^33, C_6^11072 <= M^44217,
    grouped slice inequality through k=6, and exact 53,900 six-cube slice-plus-vertex injection, PLUS
    genuinely non-degenerate nonlinear-carry round trips at d=6 (N=6, M=64) and d=14 (N=14, M=16384)."""
    total_sections = 0
    total_6cubes = 0
    for N in (1, 2):
        g = tuple(itertools.product(range(4), repeat=N))
        parity = {x: tuple(v % 2 for v in x) for x in g}
        cosets = [[None] + [x for x in g if parity[x] == p] for p in itertools.product((0, 1), repeat=N)]
        add = {(x, y): tuple((a + b) % 4 for a, b in zip(x, y)) for x, y in itertools.product(g, repeat=2)}
        neg = {x: tuple((-a) % 4 for a in x) for x in g}
        sub = {(x, y): add[(x, neg[y])] for x, y in itertools.product(g, repeat=2)}

        def slice_set(s_f: frozenset, z: tuple[int, ...]) -> frozenset:
            return frozenset(x for x in s_f if add[(x, z)] in s_f)

        @lru_cache(None)
        def count_d(s_f: frozenset, d_cur: int) -> int:
            if not s_f:
                return 0
            if d_cur == 0:
                return len(s_f)
            return sum(count_d(slice_set(s_f, z), d_cur - 1) for z in g)

        def iter_6cubes(b_pt, verts, steps, supp):
            if len(steps) == 6:
                yield (b_pt,) + steps
                return
            for v in g:
                sh = frozenset(add[(x, v)] for x in verts)
                if sh <= supp:
                    yield from iter_6cubes(b_pt, verts | sh, steps + (v,), supp)

        for chosen in itertools.product(*cosets):
            s_f = frozenset(x for x in chosen if x is not None)
            if not s_f:
                continue
            total_sections += 1
            M = len(s_f)
            mult = Counter(sub[(y, x)] for x, y in itertools.product(s_f, repeat=2))
            require(sum(r ** 8 for r in mult.values()) ** 4 <= M ** 33, "E_8^4 <= M^33 failed")
            c6 = count_d(s_f, 6)
            require(c6 ** 11072 <= M ** 44217, "C_6^11072 <= M^44217 failed")
            for k_val in range(3, 7):
                m_val = 1 << (k_val - 1)
                require(count_d(s_f, m_val - 1) <= M ** k_val, "Elementary C_{m-1} <= M^k failed")
                rhs_s = sum(mult[z] * count_d(slice_set(s_f, z), m_val - 2) for z in mult)
                require(count_d(s_f, 2 * m_val - 2) <= rhs_s, f"Grouped bound failed at k={k_val}")
            seen = set()
            for start in s_f:
                for cube in iter_6cubes(start, frozenset([start]), (), s_f):
                    b_pt, a, c_s, z, d_s, e_s, f_s = cube
                    u = add[(a, e_s)]
                    w_v = add[(c_s, f_s)]
                    t_v = add[(add[(d_s, e_s)], f_s)]
                    code = (z, b_pt, u, w_v, t_v)
                    require(code not in seen, "6-cube slice code collision")
                    seen.add(code)
            require(len(seen) == c6, "6-cube count mismatch")
            total_6cubes += c6

    require(total_sections == 632 and total_6cubes == 53900, f"Unexpected totals: {(total_sections, total_6cubes)}")

    # Genuinely non-degenerate nonlinear-carry round trips at d=6 (N=6, M=64) and d=14 (N=14, M=16,384)
    nondeg_tested = 0
    for d_dim, k_dim in ((6, 3), (14, 4)):
        S_nd, cube_nd = build_nondegenerate_nonlinear_cube(d_dim)
        verify_slice_encode_decode_general(S_nd, d_dim, k_dim, cube_nd)
        nondeg_tested += 1

    return {"sections": total_sections, "six_cubes": total_6cubes, "nondeg_tested": nondeg_tested}


# ---------------------------------------------------------------------------
# Adversarial Negative-Control Mutation Self-Tests (12 Mutants)
# ---------------------------------------------------------------------------

def run_mutation_selftests(cert_k2: dict, cert_k3: dict, cert_k8: dict) -> int:
    mutants: list[tuple[str, object, str | None]] = []

    # M1: Corrupt CAP weight on 2D+2T in cert_q7_k2_8_3.json (2 -> 1)
    def m1() -> None:
        bad = copy.deepcopy(cert_k2)
        bad["ineqs"][1][0] = 1
        verify_q7_k2_partial_section_cert(bad)
    mutants.append(("M1_corrupt_k2_torsion_cap_weight", m1, None))

    # M2: Inject a CLOSED 2-torsion CAP row <2V> into sheared k=3 cert (destroying ambient-N independence)
    def m2() -> None:
        bad = copy.deepcopy(cert_k3)
        bad["ineqs"].append([1, ["CAP", [[0, 2, 0, 0, 0]], 1]])
        verify_sheared_q7_k3_partial_section_cert(bad)
    mutants.append(("M2_inject_closed_torsion_into_sheared_k3", m2, "breaks ambient-N independence"))

    # M3: Corrupt a SUB inequality weight in cert_q7_k2_8_3.json
    def m3() -> None:
        bad = copy.deepcopy(cert_k2)
        bad["ineqs"][5][0] += 1
        verify_q7_k2_partial_section_cert(bad)
    mutants.append(("M3_corrupt_k2_sub_weight", m3, None))

    # M4: Falsify crossover threshold 38/27 -> 37/27
    def m4() -> None:
        verify_crossover_and_grenfell_comparison(F(5, 2), F(1, 6), F(66, 19), claimed_crossover=F(37, 27))
    mutants.append(("M4_wrong_crossover_37_27", m4, None))

    # M5: Include uncovered endpoint d = 3 (or d = 6) in disjoint-mask window
    def m5() -> None:
        check_disjoint_mask_window([2, 3, 4])
    mutants.append(("M5_uncovered_dim_d3", m5, None))

    # M6: Run cube reconstruction on a non-parity-injective set S = {(0,), (2,)} in Z/4Z
    def m6() -> None:
        verify_exact_cube_reconstruction([(0,), (2,)], 1, 2)
    mutants.append(("M6_non_parity_section_rejected", m6, None))

    # M7: Falsify endpoint count C_3({0,1}^2) from 64 to 63
    def m7() -> None:
        verify_boolean_cube_endpoint(expected_c3_m2=63)
    mutants.append(("M7_wrong_endpoint_count_63", m7, None))

    # M8: Inject float literal into AST zero-float checker
    def m8() -> None:
        enforce_zero_float_src("x = 1.5\n", "<mutant>")
    mutants.append(("M8_float_literal_rejected", m8, None))

    # M9 (v2): Inject a CLOSED 2-torsion CAP row <2V> into sheared k=8 cert
    def m9() -> None:
        bad = copy.deepcopy(cert_k8)
        bad["ineqs"].append([1, ["CAP", [[0, 2, 0, 0, 0]], 1]])
        verify_sheared_q7_k8_partial_section_cert(bad)
    mutants.append(("M9_inject_closed_torsion_into_sheared_k8", m9, "breaks ambient-N independence"))

    # M10 (v2): Corrupt the first SUB row (index 4) weight in sheared k=8 cert
    def m10() -> None:
        bad = copy.deepcopy(cert_k8)
        require(bad["ineqs"][4][1][0] == "SUB", "Expected SUB row at index 4")
        bad["ineqs"][4][0] += 1
        verify_sheared_q7_k8_partial_section_cert(bad)
    mutants.append(("M10_corrupt_k8_sub_weight", m10, "failed to telescope"))

    # M11 (v2): Falsify boosted eps_3 saving 71/11072 -> 72/11072
    def m11() -> None:
        verify_moment_recurrences(claimed_eps3=F(72, 11072))
    mutants.append(("M11_wrong_boosted_eps3", m11, "Boosted eps3"))

    # M12 (v2): Corrupt T by dropping direction 6 on a non-degenerate nonlinear-carry 6-cube
    def m12() -> None:
        S6, cube6 = build_nondegenerate_nonlinear_cube(6)
        verify_slice_encode_decode_general(S6, 6, 3, cube6, drop_t_last=True)
    mutants.append(("M12_corrupted_T_fails_6cube_recovery", m12, "recovery failed"))

    for name, fn, expected_substr in mutants:
        try:
            fn()
        except VerificationError as exc:
            if expected_substr is not None and expected_substr not in str(exc):
                raise VerificationError(
                    f"Mutant {name} failed for unexpected reason: {exc!r} (expected {expected_substr!r})"
                )
            continue
        raise VerificationError(f"Adversarial mutant {name} unexpectedly PASSED!")
    return len(mutants)


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-float verifier for Lifted Affine GHZ Cubes (v2).")
    parser.add_argument("--selftest", action="store_true", help="Also run all 12 negative-control mutants.")
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    src_path = Path(__file__).resolve()
    nodes = enforce_zero_float_src(src_path.read_text(encoding="utf-8"), str(src_path.name))
    print(f"[AST Zero-Float Audit] PASS (1 Python file checked; {nodes} AST nodes; 0 float literals/calls)")

    cert_k2 = json.loads((here / "cert_q7_k2_8_3.json").read_text(encoding="utf-8"))
    cert_k3 = json.loads((here / "cert_q7_k3_sheared_66_19.json").read_text(encoding="utf-8"))
    cert_k8 = json.loads((here / "cert_q7_k8_sheared_33_4.json").read_text(encoding="utf-8"))

    c_e2_M, c_e2_N = verify_q7_k2_partial_section_cert(cert_k2)
    c_e3_M, c_e3_N = verify_sheared_q7_k3_partial_section_cert(cert_k3)
    c_e8_M, c_e8_N = verify_sheared_q7_k8_partial_section_cert(cert_k8)
    print(
        f"[Suite 1: Pure-Shannon Q7 Certificates] PASS "
        f"(E_2 <= M^({c_e2_M}) * 2^({c_e2_N}*N); E_3 <= M^({c_e3_M}), E_8 <= M^({c_e8_M}) with N-coeff={c_e3_N},{c_e8_N})"
    )

    cmp_info = verify_crossover_and_grenfell_comparison(c_e2_M, c_e2_N, c_e3_M)
    print(
        f"[Suite 2: Crossover & Grenfell Comparison] PASS "
        f"(CS E_2 <= M^({cmp_info['cs_exponent']}), crossover={cmp_info['crossover']}*n, "
        f"saving@3n/2={cmp_info['saving_at_3_2']}*n, slope 1/2 > gamma={cmp_info['gamma_liao']})"
    )

    n_in, n_out = verify_mask_window_and_pigeonhole()
    print(
        f"[Suite 3: Disjoint-Mask Window & Pigeonhole] PASS "
        f"({n_in} in-window dims checked and {n_out} uncovered dims counted in [2, 512]; "
        f"pigeonhole overlap verified at d=3,6,12; boolean-ring recovery verified for in-window d<=64)"
    )

    n1, n2, cube_summary = verify_finite_partial_sections()
    print(
        f"[Suite 4: Finite Partial Sections & Cube Injection] PASS "
        f"(exhaustive N=1: {n1}, N=2: {n2} sections; exact cube counts across 3 samples: {cube_summary})"
    )

    ep = verify_boolean_cube_endpoint()
    print(
        f"[Suite 5: Boolean-Cube Endpoint Obstruction] PASS "
        f"(C_d({{0,1}})=2(d+1) for d=1..6; C_3({{0,1}}^2)={ep['C3_bool2']}=M^3)"
    )

    rec = verify_moment_recurrences()
    ex6 = verify_exhaustive_6cubes_and_nondegenerate()
    print(
        f"[Suite 6: All-Non-Endpoint Dichotomy (v2)] PASS "
        f"(eps_3={rec['eps3']}, elem eps_3={rec['eps3_elem']}, eps_4>10^-7; "
        f"{ex6['sections']} sections, {ex6['six_cubes']} 6-cubes, {ex6['nondeg_tested']} non-deg d=6,14 round trips)"
    )

    if args.selftest:
        n_mut = run_mutation_selftests(cert_k2, cert_k3, cert_k8)
        print(f"[Adversarial Mutation Self-Tests] PASS ({n_mut}/{n_mut} negative-control mutants rejected)")

    print("ALL ZERO-FLOAT VERIFICATIONS SUCCEEDED.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
