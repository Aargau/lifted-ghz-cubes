module

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lifted Affine GHZ Cubes — Zero-Import Lean 4.37.1 Formalization

Formalizes the algebraic, combinatorial, and exact-arithmetic backbone of
*Improved Bounds on Lifted Affine GHZ Cubes via Parity-Section Energy Certificates*:

1. **Mod-2 / Mod-4 Affine Cube Reconstruction (`Section 1`):**
   - Exact natural-number inclusion-exclusion identity for subset sums over `Fin d`;
   - Mod-2 symmetric-difference recovery `w(B △ D) ≡ w(B) + w(D) + w(∅) (mod 2)`;
   - Mod-4 doubled intersection identity `2 w(B ∩ D) + w(B △ D) ≡ w(B) + w(D) + w(∅) (mod 4)`;
   - Parity equivalence `(2a) % 4 = (2b) % 4 ↔ a % 2 = b % 2`;
   - Disjoint-mask parallelogram identity `w(B ∪ D) + w(∅) = w(B) + w(D)`.

2. **Disjoint-Mask Window & Pigeonhole Sharpness (`Section 2`):**
   - For `k ≥ 2` and `2^(k-1) ≤ d ≤ 3 * 2^(k-2) - 1`, the top two binary bit masks on `[1, d]`
     are nonempty and disjoint;
   - Converse pigeonhole theorem: any family of `k ≥ 2` masks covering and separating `Fin d`
     that contains a disjoint pair forces `d ≤ 3 * 2^(k-2) - 1`.

3. **Exact Rational Certificate Arithmetic & Grenfell Comparison (`Section 3`):**
   - Deduction of `12 e2 ≤ 30 m + 4 n` (`E_2(S) ≤ M^(5/2) 2^(n/3)`) from the `Q7` capacity rows;
   - Deduction of `19 e2 ≤ 52 m` (`E_2(S) ≤ M^(52/19)`) from `19 e3 ≤ 66 m` and Cauchy–Schwarz;
   - Exact crossover `38 n < 27 m ↔ (5/2) m + (1/3) n < (52/19) m`;
   - Exact `5n/12` saving at `m = 3n/2` and strict slope domination `1/2 > 24891/729773` over
     Grenfell (`hexagon:2701.00558v1`, Corollary 6).

4. **Boolean-Cube Endpoint Characterization (`Section 4`):**
   - Exact characterization of valid 1D affine `d`-cubes inside `{0, 1} ⊆ Z/4Z`:
     `x0 ∈ {0, 1}` with at most one nonzero step (`1` if `x0 = 0`, `3` if `x0 = 1`),
     together with the endpoint arithmetic identity `2 * ((2^k - 1) + 1) = 2^(k + 1)`.

5. **All-Non-Endpoint Slice-Plus-Vertex & Moment-Boosting Arithmetic (`Section 5`, v2):**
   - Exact set-intersection and slice-disjointness identities `{i, i + m} ∩ {m, ..., 2m - 2} = {i + m}`
     and `(m - 1) ∉ {i, i + m} ∪ {m, ..., 2m - 2}` for `1 ≤ i ≤ m - 2`;
   - Sheared `k = 8` capacity arithmetic `E_8(S) ≤ M^(33/4)` and one-shot `C_6(S) ≤ M^(4 - 1/400)`;
   - Cleared-denominator rational algebra for both moment-boosting recurrences:
     `(p', q') = ((11p + 4)/7, 11q/14)` (from `6J ≤ 11 P_3 + 13 A_3`, giving `ε_3 = 71/11072` and
     `C_6(S) ≤ M^(44217/11072)`) and `(p', q') = ((8p + 2)/5, 4q/5)` (from elementary `4J ≤ 11h + 2i`).

Note on verification scope: the three underlying 5-variable pure-Shannon `Q7` entropy identities
(`8/3`, sheared `66/19`, and sheared `33/4`) are certified independently by the zero-float
Howell-submodule & Pontryagin-meet verifier `verifiers/verify_lifted_ghz_cubes.py`. The hand-written
definitions `maskSum`, `cubeVal`, `isBoolCube1D`, and `isValidSingleStep` correspond to the prose
definitions in `paper/lifted_ghz_cubes.tex`.
-/

namespace LiftedGhzCubes

/-! ## Section 1: Mod-2 / Mod-4 Affine Cube Reconstruction Identities -/

public def maskSum : ∀ {d : Nat}, (Fin d → Nat) → (Fin d → Bool) → Nat
  | 0, _, _ => 0
  | _ + 1, h, B =>
    (if B 0 then h 0 else 0) + maskSum (fun i => h i.succ) (fun i => B i.succ)

public def cubeVal {d : Nat} (x0 : Nat) (h : Fin d → Nat) (B : Fin d → Bool) : Nat :=
  x0 + maskSum h B

public theorem maskSum_false {d : Nat} (h : Fin d → Nat) :
    maskSum h (fun _ => false) = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp [maskSum, ih]

public theorem maskSum_congr {d : Nat} (h : Fin d → Nat) (B D : Fin d → Bool)
    (hBD : ∀ i, B i = D i) :
    maskSum h B = maskSum h D := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [maskSum, hBD 0]
    exact congrArg _ (ih (fun i => h i.succ) (fun i => B i.succ) (fun i => D i.succ) (fun i => hBD i.succ))

public theorem maskSum_add_eq {d : Nat} (h : Fin d → Nat) (B D : Fin d → Bool) :
    maskSum h B + maskSum h D =
      maskSum h (fun i => xor (B i) (D i)) + 2 * maskSum h (fun i => B i && D i) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have hrec := ih (fun i => h i.succ) (fun i => B i.succ) (fun i => D i.succ)
    simp only [maskSum]
    rcases Bool.eq_false_or_eq_true (B 0) with hB | hB <;>
      rcases Bool.eq_false_or_eq_true (D 0) with hD | hD <;>
      simp [hB, hD] <;> omega

public theorem cubeVal_add_exact {d : Nat} (x0 : Nat) (h : Fin d → Nat) (B D : Fin d → Bool) :
    cubeVal x0 h B + cubeVal x0 h D + cubeVal x0 h (fun _ => false) =
      cubeVal x0 h (fun i => xor (B i) (D i)) + 2 * cubeVal x0 h (fun i => B i && D i) := by
  have hsum := maskSum_add_eq h B D
  simp only [cubeVal, maskSum_false]
  omega

public theorem z4_cube_symmDiff_mod2 {d : Nat} (x0 : Nat) (h : Fin d → Nat) (B D : Fin d → Bool) :
    cubeVal x0 h (fun i => xor (B i) (D i)) % 2 =
      (cubeVal x0 h B + cubeVal x0 h D + cubeVal x0 h (fun _ => false)) % 2 := by
  have h := cubeVal_add_exact x0 h B D
  omega

public theorem z4_cube_inter_twice_mod4 {d : Nat} (x0 : Nat) (h : Fin d → Nat) (B D : Fin d → Bool) :
    (2 * cubeVal x0 h (fun i => B i && D i) + cubeVal x0 h (fun i => xor (B i) (D i))) % 4 =
      (cubeVal x0 h B + cubeVal x0 h D + cubeVal x0 h (fun _ => false)) % 4 := by
  have h := cubeVal_add_exact x0 h B D
  omega

public theorem z4_two_mul_eq_iff_mod2 (a b : Nat) :
    (2 * a) % 4 = (2 * b) % 4 ↔ a % 2 = b % 2 := by
  omega

public theorem z4_disjoint_masks_parallelogram {d : Nat} (x0 : Nat) (h : Fin d → Nat)
    (B D : Fin d → Bool) (hdisj : ∀ i, !(B i && D i) = true) :
    cubeVal x0 h B + cubeVal x0 h D =
      cubeVal x0 h (fun i => B i || D i) + cubeVal x0 h (fun _ => false) := by
  have hsum := maskSum_add_eq h B D
  have hinter : maskSum h (fun i => B i && D i) = 0 := by
    rw [maskSum_congr h (fun i => B i && D i) (fun _ => false)]
    · exact maskSum_false h
    · intro i
      have hi := hdisj i
      cases hb : B i <;> cases hd : D i <;> simp [hb, hd] at hi ⊢
  have hunion : maskSum h (fun i => xor (B i) (D i)) = maskSum h (fun i => B i || D i) := by
    apply maskSum_congr
    intro i
    have hi := hdisj i
    cases hb : B i <;> cases hd : D i <;> simp [hb, hd] at hi ⊢
  simp only [cubeVal, maskSum_false] at *
  omega

/-! ## Section 2: Disjoint-Mask Window & Pigeonhole Sharpness -/

public theorem bitMask_top_two_disjoint (k j : Nat) (hk : 2 ≤ k)
    (hj : j ≤ 3 * 2 ^ (k - 2) - 1) :
    ¬ ((j / 2 ^ (k - 1)) % 2 = 1 ∧ (j / 2 ^ (k - 2)) % 2 = 1) := by
  intro ⟨hhi, hlo⟩
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ]
    omega
  have hpos : 0 < 2 ^ (k - 2) := Nat.pow_pos (by omega)
  have hq : j / 2 ^ (k - 2) < 3 := by
    apply Nat.div_lt_of_lt_mul
    omega
  have hq2 : (j / 2 ^ (k - 2)) / 2 = j / 2 ^ (k - 1) := by
    rw [Nat.div_div_eq_div_mul, hpow, Nat.mul_comm]
  rw [← hq2] at hhi
  generalize j / 2 ^ (k - 2) = q at hq hlo hhi
  omega

public theorem bitMask_top_two_nonempty (k d : Nat) (hk : 2 ≤ k) (hd : 2 ^ (k - 1) ≤ d) :
    (1 ≤ 2 ^ (k - 1) ∧ 2 ^ (k - 1) ≤ d ∧ (2 ^ (k - 1) / 2 ^ (k - 1)) % 2 = 1) ∧
    (1 ≤ 2 ^ (k - 2) ∧ 2 ^ (k - 2) ≤ d ∧ (2 ^ (k - 2) / 2 ^ (k - 2)) % 2 = 1) := by
  have hpos1 : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
  have hpos2 : 0 < 2 ^ (k - 2) := Nat.pow_pos (by omega)
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ]
    omega
  refine ⟨⟨by omega, hd, by rw [Nat.div_self hpos1]⟩,
          ⟨by omega, by omega, by rw [Nat.div_self hpos2]⟩⟩

private theorem fin_succ_inj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)

private theorem fin_injective_le : ∀ {d m : Nat} (g : Fin d → Fin m),
    (∀ i j, g i = g j → i = j) → d ≤ m
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, g, _ => Fin.elim0 (g 0)
  | d + 1, m + 1, g, hg => by
    let g0 := g 0
    have hne : ∀ i : Fin d, g i.succ ≠ g0 := by
      intro i h
      have := hg i.succ 0 h
      exact Fin.succ_ne_zero i this
    let g' : Fin d → Fin m := fun i =>
      if hlt : (g i.succ).val < m then
        ⟨(g i.succ).val, hlt⟩
      else
        ⟨g0.val, by
          have hgi_eq : (g i.succ).val = m := by
            have := (g i.succ).isLt; omega
          have hne_val : (g i.succ).val ≠ g0.val := fun hv => hne i (Fin.ext hv)
          have := g0.isLt
          omega⟩
    have hg' : ∀ i j, g' i = g' j → i = j := by
      intro i j hij
      have hval : (g' i).val = (g' j).val := congrArg Fin.val hij
      dsimp only [g'] at hval
      by_cases hi : (g i.succ).val < m <;> by_cases hj : (g j.succ).val < m
      · simp only [hi, hj, dite_true] at hval
        exact fin_succ_inj (hg i.succ j.succ (Fin.ext hval))
      · simp only [hi, hj, dite_true, dite_false] at hval
        exact False.elim (hne i (Fin.ext hval))
      · simp only [hi, hj, dite_true, dite_false] at hval
        exact False.elim (hne j (Fin.ext hval.symm))
      · have hvi : (g i.succ).val = m := by have := (g i.succ).isLt; omega
        have hvj : (g j.succ).val = m := by have := (g j.succ).isLt; omega
        exact fin_succ_inj (hg i.succ j.succ (Fin.ext (hvi.trans hvj.symm)))
    have ih := fin_injective_le g' hg'
    omega

private def encodeBits : ∀ {k : Nat}, (Fin k → Bool) → Nat
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * encodeBits (fun i => b i.succ)

private theorem encodeBits_lt {k : Nat} (b : Fin k → Bool) : encodeBits b < 2 ^ k := by
  induction k with
  | zero => simp [encodeBits]
  | succ n ih =>
    have h := ih (fun i => b i.succ)
    simp only [encodeBits, Nat.pow_succ]
    cases hb : b 0 <;> simp <;> omega

private theorem encodeBits_eq_zero_iff {k : Nat} (b : Fin k → Bool) :
    encodeBits b = 0 ↔ ∀ i, b i = false := by
  induction k with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro h i
      simp only [encodeBits] at h
      have h0 : b 0 = false := by cases hb : b 0 <;> simp [hb] at h ⊢
      have hrest : encodeBits (fun j => b j.succ) = 0 := by cases hb : b 0 <;> simp [hb] at h; omega
      have htail := (ih (fun j => b j.succ)).mp hrest
      refine Fin.cases h0 htail i
    · intro hall
      simp only [encodeBits, hall 0, Bool.false_eq_true, ite_false]
      have htail := (ih (fun j => b j.succ)).mpr (fun j => hall j.succ)
      omega

private theorem encodeBits_injective {k : Nat} (b c : Fin k → Bool)
    (h : encodeBits b = encodeBits c) : ∀ i, b i = c i := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [encodeBits] at h
    have h0 : b 0 = c 0 := by
      cases hb : b 0 <;> cases hc : c 0 <;> simp [hb, hc] at h ⊢ <;> omega
    have hrest : encodeBits (fun j => b j.succ) = encodeBits (fun j => c j.succ) := by
      cases hb : b 0 <;> cases hc : c 0 <;> simp [hb, hc] at h <;> omega
    have htail := ih (fun j => b j.succ) (fun j => c j.succ) hrest
    intro i
    exact Fin.cases h0 htail i

private theorem encodeBits_mod4_ne_three {n : Nat} (b : Fin (n + 2) → Bool)
    (hdisj : ¬ (b 0 = true ∧ b 1 = true)) :
    encodeBits b % 4 ≠ 3 := by
  have hdef :
      encodeBits b =
        (if b 0 then 1 else 0) +
          2 * ((if b 1 then 1 else 0) + 2 * encodeBits (fun j => b j.succ.succ)) := rfl
  rw [hdef]
  cases hb0 : b 0 <;> cases hb1 : b 1
  · simp; omega
  · simp; omega
  · simp; omega
  · exact False.elim (hdisj ⟨hb0, hb1⟩)

private def finSwap {k : Nat} (u v : Fin k) (x : Fin k) : Fin k :=
  if x = u then v else if x = v then u else x

private theorem finSwap_involutive {k : Nat} (u v x : Fin k) :
    finSwap u v (finSwap u v x) = x := by
  unfold finSwap
  by_cases h1 : x = u
  · by_cases huv : v = u
    · simp [h1, huv]
    · simp [h1, huv]
  · by_cases h2 : x = v
    · have hvu : v ≠ u := fun h => h1 (h2.trans h)
      simp [h2, hvu]
    · simp [h1, h2]

public theorem pigeonhole_disjoint_mask_sharpness {d k : Nat} (hk : 2 ≤ k)
    (f : Fin d → Fin k → Bool)
    (hsep : ∀ i j, (∀ r, f i r = f j r) → i = j)
    (hcov : ∀ i, ∃ r, f i r = true)
    (r1 r2 : Fin k) (hr : r1 ≠ r2)
    (hdisj : ∀ i, ¬ (f i r1 = true ∧ f i r2 = true)) :
    d ≤ 3 * 2 ^ (k - 2) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hn_sub : n + 2 - 2 = n := by omega
  rw [hn_sub]
  let c0 : Fin (n + 2) := 0
  let c1 : Fin (n + 2) := 1
  let s1 := finSwap c0 r1
  let r2' := s1 r2
  let perm : Fin (n + 2) → Fin (n + 2) := fun x => s1 (finSwap c1 r2' x)
  have hperm_surj : ∀ y, ∃ x, perm x = y := by
    intro y
    refine ⟨finSwap c1 r2' (s1 y), ?_⟩
    dsimp only [perm, s1]
    rw [finSwap_involutive, finSwap_involutive]
  have hperm0 : perm c0 = r1 := by
    have hc1_ne : c0 ≠ c1 := by
      intro h; have := congrArg Fin.val h; simp [c0, c1] at this
    have hr2'_ne : c0 ≠ r2' := by
      intro h
      have h1 : s1 c0 = s1 r2' := congrArg s1 h
      have h2 : s1 c0 = r1 := by simp [s1, finSwap]
      have h3 : s1 r2' = r2 := finSwap_involutive c0 r1 r2
      exact hr (h2.symm.trans (h1.trans h3))
    dsimp only [perm]
    have hsw : finSwap c1 r2' c0 = c0 := by simp [finSwap, hc1_ne, hr2'_ne]
    rw [hsw]
    simp [s1, finSwap]
  have hperm1 : perm c1 = r2 := by
    dsimp only [perm]
    have hsw : finSwap c1 r2' c1 = r2' := by simp [finSwap]
    rw [hsw]
    exact finSwap_involutive c0 r1 r2
  let f' : Fin d → Fin (n + 2) → Bool := fun i x => f i (perm x)
  have hdisj' : ∀ i, ¬ (f' i 0 = true ∧ f' i 1 = true) := by
    intro i
    change ¬ (f i (perm c0) = true ∧ f i (perm c1) = true)
    rw [hperm0, hperm1]
    exact hdisj i
  have hnz' : ∀ i, encodeBits (f' i) ≠ 0 := by
    intro i hz
    have hall := (encodeBits_eq_zero_iff (f' i)).mp hz
    rcases hcov i with ⟨r, hr_true⟩
    rcases hperm_surj r with ⟨x, hx⟩
    have hfx := hall x
    simp only [f', hx] at hfx
    rw [hfx] at hr_true
    exact Bool.noConfusion hr_true
  have hmod4 : ∀ i, encodeBits (f' i) % 4 ≠ 3 :=
    fun i => encodeBits_mod4_ne_three (f' i) (hdisj' i)
  let compress : Nat → Nat := fun x => 3 * (x / 4) + (x % 4)
  have hcomp_bound : ∀ i, compress (encodeBits (f' i)) - 1 < 3 * 2 ^ n - 1 := by
    intro i
    have hlt := encodeBits_lt (f' i)
    have hnz := hnz' i
    have hm4 := hmod4 i
    have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hq : encodeBits (f' i) / 4 < 2 ^ n := by
      apply Nat.div_lt_of_lt_mul
      omega
    dsimp only [compress]
    omega
  let g : Fin d → Fin (3 * 2 ^ n - 1) :=
    fun i => ⟨compress (encodeBits (f' i)) - 1, hcomp_bound i⟩
  have hg : ∀ i j, g i = g j → i = j := by
    intro i j hij
    have hv : compress (encodeBits (f' i)) - 1 = compress (encodeBits (f' j)) - 1 := congrArg Fin.val hij
    have hni := hnz' i
    have hnj := hnz' j
    have hmi := hmod4 i
    have hmj := hmod4 j
    have hci_pos : 0 < compress (encodeBits (f' i)) := by dsimp only [compress]; omega
    have hcj_pos : 0 < compress (encodeBits (f' j)) := by dsimp only [compress]; omega
    have hceq : compress (encodeBits (f' i)) = compress (encodeBits (f' j)) := by omega
    have heq : encodeBits (f' i) = encodeBits (f' j) := by
      dsimp only [compress] at hceq
      omega
    have hfeq := encodeBits_injective (f' i) (f' j) heq
    apply hsep i j
    intro r
    rcases hperm_surj r with ⟨x, hx⟩
    have := hfeq x
    simp only [f', hx] at this
    exact this
  exact fin_injective_le g hg

/-! ## Section 3: Exact Rational Certificate & Comparison Arithmetic -/

/-- From the scale-12 `Q7` capacity rows `16 H(D) + 2 H(2D+2T) + 7 H(B,C)` on `S ⊆ (Z/4Z)^(2n)`
    of size `M` (`H(D) ≤ m`, `H(B,C) ≤ 2m`, `H(2D+2T) ≤ 2n`), we obtain `12 e2 ≤ 30 m + 4 n`,
    i.e., `E_2(S) ≤ M^(5/2) 2^(n/3)`. -/
public theorem e2_from_q7_capacity_bound (e2 m n hD h2DT hBC : Nat)
    (hcert : 12 * e2 ≤ 16 * hD + 2 * h2DT + 7 * hBC)
    (hcD : hD ≤ m) (hc2DT : h2DT ≤ 2 * n) (hcBC : hBC ≤ 2 * m) :
    12 * e2 ≤ 30 * m + 4 * n := by
  omega

/-- From the scale-19 sheared `Q7` bound `19 e3 ≤ 66 m` (zero 2-torsion rows) and
    Cauchy–Schwarz `2 e2 ≤ 2 m + e3`, we obtain `19 e2 ≤ 52 m` (`E_2(S) ≤ M^(52/19)`). -/
public theorem e2_from_sheared_e3_cauchy_schwarz (e2 e3 m : Nat)
    (he3 : 19 * e3 ≤ 66 * m) (hcs : 2 * e2 ≤ 2 * m + e3) :
    19 * e2 ≤ 52 * m := by
  omega

/-- Exact cleared-denominator crossover between `(5/2) m + (1/3) n` and `(52/19) m`:
    `E_2` bound `M^(5/2) 2^(n/3)` beats `M^(52/19)` iff `27 m > 38 n` (`log_2 M > (38/27) n`). -/
public theorem crossover_threshold_exact (m n : Nat) :
    19 * (30 * m + 4 * n) < 12 * (52 * m) ↔ 38 * n < 27 * m := by
  omega

/-- At `log_2 M ≥ (3/2) n`, the saving `(1/2) log_2 M - (1/3) n` is at least `(5/12) n` bits
    (written in cleared-denominator form: `6 m - 4 n ≥ 5 n`), and the above-threshold slope `1/2`
    strictly exceeds Grenfell's Liao-backed slope `γ = 24891 / 729773`. -/
public theorem saving_at_three_halves_n_and_slope (m n : Nat) (hm : 3 * n ≤ 2 * m) :
    5 * n + 4 * n ≤ 6 * m ∧ 24891 * 2 < 729773 := by
  omega

/-- Full-section specialization (`m = 2 n` in `(Z/4Z)^(2n)`): `(5/2) m + (1/3) n = (16/3) n = (8/3) (2n)`. -/
public theorem full_section_recovers_eight_thirds (n : Nat) :
    30 * (2 * n) + 4 * n = 12 * (16 * n) / 3 ∧ 3 * (30 * (2 * n) + 4 * n) = 12 * 16 * n := by
  omega

/-! ## Section 4: Boolean-Cube `{0, 1}` Single-Coordinate Endpoint Obstruction -/

public def isBoolCube1D {d : Nat} (x0 : Nat) (h : Fin d → Nat) : Prop :=
  ∀ A : Fin d → Bool, cubeVal x0 h A % 4 < 2

public def isValidSingleStep {d : Nat} (x0 : Nat) (h : Fin d → Nat) : Prop :=
  (x0 % 4 = 0 ∧ (∀ i, h i % 4 = 0 ∨ h i % 4 = 1) ∧
    (∀ i j, i ≠ j → h i % 4 = 1 → h j % 4 = 1 → False)) ∨
  (x0 % 4 = 1 ∧ (∀ i, h i % 4 = 0 ∨ h i % 4 = 3) ∧
    (∀ i j, i ≠ j → h i % 4 = 3 → h j % 4 = 3 → False))

private theorem maskSum_singleton {d : Nat} (h : Fin d → Nat) (idx : Fin d) :
    maskSum h (fun j => j == idx) = h idx := by
  induction d with
  | zero => exact Fin.elim0 idx
  | succ n ih =>
    refine Fin.cases ?_ ?_ idx
    · simp only [maskSum, beq_self_eq_true, ite_true]
      have hrest : maskSum (fun i => h i.succ) (fun i => i.succ == (0 : Fin (n + 1))) = 0 := by
        rw [maskSum_congr (fun i => h i.succ) (fun i => i.succ == (0 : Fin (n + 1))) (fun _ => false)]
        · exact maskSum_false _
        · intro i
          have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
          exact beq_false_of_ne hne
      omega
    · intro j
      have h0 : ((0 : Fin (n + 1)) == j.succ) = false := beq_false_of_ne (Fin.succ_ne_zero j).symm
      simp only [maskSum, h0, Bool.false_eq_true, ite_false, Nat.zero_add]
      have hcongr : maskSum (fun i => h i.succ) (fun i => i.succ == j.succ) =
          maskSum (fun i => h i.succ) (fun i => i == j) := by
        apply maskSum_congr
        intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.succ ≠ j.succ := fun h => hij (fin_succ_inj h)
          rw [beq_false_of_ne hne, beq_false_of_ne hij]
      rw [hcongr]
      exact ih (fun i => h i.succ) j

private theorem maskSum_pair {d : Nat} (h : Fin d → Nat) (i j : Fin d) (hij : i ≠ j) :
    maskSum h (fun t => (t == i) || (t == j)) = h i + h j := by
  have hdisj : ∀ t : Fin d, !((t == i) && (t == j)) = true := by
    intro t
    by_cases hti : t = i
    · subst hti; simp [beq_false_of_ne hij]
    · simp [beq_false_of_ne hti]
  have hpar := z4_disjoint_masks_parallelogram 0 h (fun t => t == i) (fun t => t == j) hdisj
  simp only [cubeVal, maskSum_false, Nat.zero_add, Nat.add_zero] at hpar
  rw [maskSum_singleton h i, maskSum_singleton h j] at hpar
  exact hpar.symm

private theorem maskSum_mod4_zero {d : Nat} (h : Fin d → Nat) (A : Fin d → Bool)
    (hz : ∀ i, h i % 4 = 0) :
    maskSum h A % 4 = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [maskSum]
    have h0 := hz 0
    have hrest := ih (fun i => h i.succ) (fun i => A i.succ) (fun i => hz i.succ)
    cases hA : A 0 <;> simp <;> omega

private theorem maskSum_mod4_at_most_one {d : Nat} (h : Fin d → Nat) (step : Nat)
    (hstep : ∀ i, h i % 4 = 0 ∨ h i % 4 = step)
    (huniq : ∀ i j, i ≠ j → h i % 4 = step → h j % 4 = step → False)
    (A : Fin d → Bool) :
    maskSum h A % 4 = 0 ∨ maskSum h A % 4 = step % 4 := by
  induction d with
  | zero => left; rfl
  | succ n ih =>
    have htail := ih (fun i => h i.succ)
      (fun i => hstep i.succ)
      (fun i j hij hi hj => huniq i.succ j.succ (fun heq => hij (fin_succ_inj heq)) hi hj)
      (fun i => A i.succ)
    simp only [maskSum]
    cases hA0 : A 0
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      exact htail
    · simp only [ite_true]
      rcases hstep 0 with h0z | h0s
      · rcases htail with htz | hts
        · left; omega
        · right; omega
      · have hall0 : ∀ i : Fin n, h i.succ % 4 = 0 := by
          intro i
          rcases hstep i.succ with hz | hs
          · exact hz
          · exact False.elim (huniq 0 i.succ (Fin.succ_ne_zero i).symm h0s hs)
        have htail0 := maskSum_mod4_zero (fun i => h i.succ) (fun i => A i.succ) hall0
        right; omega

public theorem bool_cube_1d_iff {d : Nat} (x0 : Nat) (h : Fin d → Nat) :
    isBoolCube1D x0 h ↔ isValidSingleStep x0 h := by
  constructor
  · intro hcube
    have hx0 := hcube (fun _ => false)
    simp only [cubeVal, maskSum_false, Nat.add_zero] at hx0
    have hx0_cases : x0 % 4 = 0 ∨ x0 % 4 = 1 := by omega
    rcases hx0_cases with hx0_0 | hx0_1
    · left
      refine ⟨hx0_0, ?_, ?_⟩
      · intro i
        have hi := hcube (fun t => t == i)
        simp only [cubeVal, maskSum_singleton] at hi
        omega
      · intro i j hij hi hj
        have hp := hcube (fun t => (t == i) || (t == j))
        simp only [cubeVal, maskSum_pair h i j hij] at hp
        omega
    · right
      refine ⟨hx0_1, ?_, ?_⟩
      · intro i
        have hi := hcube (fun t => t == i)
        simp only [cubeVal, maskSum_singleton] at hi
        omega
      · intro i j hij hi hj
        have hp := hcube (fun t => (t == i) || (t == j))
        simp only [cubeVal, maskSum_pair h i j hij] at hp
        omega
  · intro hval A
    rcases hval with ⟨hx0, hstep, huniq⟩ | ⟨hx0, hstep, huniq⟩
    · have hm := maskSum_mod4_at_most_one h 1 hstep huniq A
      simp only [cubeVal]
      rcases hm with hm0 | hm1 <;> omega
    · have hm := maskSum_mod4_at_most_one h 3 hstep huniq A
      simp only [cubeVal]
      rcases hm with hm0 | hm3 <;> omega

/-- At every endpoint `d = 2^k - 1` (`k ≥ 1`), the per-coordinate Boolean cube count `2(d + 1)`
    equals `2^(k + 1)`, so `C_d({0, 1}^m) = [2(d + 1)]^m = M^(k + 1)` with `M = 2^m`. -/
public theorem endpoint_bool_cube_matches_trivial (k : Nat) :
    2 * ((2 ^ k - 1) + 1) = 2 ^ (k + 1) := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [Nat.pow_succ]
  omega

/-! ## Section 5: All-Non-Endpoint Slice-Plus-Vertex & Moment-Boosting Arithmetic (v2) -/

/-- For `m ≥ 2` and `1 ≤ i ≤ m - 2`, intersecting the grouped pair `{i, i + m}` with
    `T = {m, ..., 2m - 2}` isolates the unique singleton `{i + m}`. -/
public theorem slice_pair_inter_T_singleton (m i x : Nat) (hi1 : 1 ≤ i) (hi2 : i + 2 ≤ m) :
    ((x = i ∨ x = i + m) ∧ (m ≤ x ∧ x ≤ 2 * m - 2)) ↔ x = i + m := by
  omega

/-- For `m ≥ 2` and `1 ≤ i ≤ m - 2`, the slice direction `m - 1` lies outside both
    `{i, i + m}` and `T = {m, ..., 2m - 2}`, so every vertex of the grouped `(m - 2)`-cube
    and the extra vertex `w(T)` lie in `S_z` (`z = v_{m-1}`). -/
public theorem slice_disjoint_from_slice_dir (m i : Nat) (hi1 : 1 ≤ i) (hi2 : i + 2 ≤ m) :
    (m - 1 ≠ i ∧ m - 1 ≠ i + m) ∧ ¬ (m ≤ m - 1 ∧ m - 1 ≤ 2 * m - 2) := by
  omega

/-- From the scale-8 sheared `Q7` capacity rows `44 H(U) + 22 H(U + V)` (zero 2-torsion rows),
    we obtain `4 e8 ≤ 33 m` (`E_8(S) ≤ M^(33/4)`). -/
public theorem e8_from_sheared_q7_capacity (e8 m hU hUV : Nat)
    (hcert : 8 * e8 ≤ 44 * hU + 22 * hUV) (hcU : hU ≤ m) (hcUV : hUV ≤ m) :
    4 * e8 ≤ 33 * m := by
  omega

/-- One-shot Hölder saving for `d = 6` (`k = 3`) from `ε_2 = 5/19` and `(p, q) = (8, 1/4)`:
    `(5/19 - 1/4) / (8 - 3 + 5/19) = 1/400`, giving `C_6(S) ≤ M^(4 - 1/400)`. -/
public theorem holder_step_saving_c6_one_shot :
    400 * (5 * 4 - 19 * 1) = 4 * (8 * 19 - 3 * 19 + 5) ∧ 4 * 400 - 1 = 1599 := by
  omega

/-- Cleared-denominator integer algebra of the `6J ≤ 11 P_3 + 13 A_3` moment-boosting step
    for any rational `p = pNum / pDen ≥ 16/11`, yielding `p' = (11p + 4)/7`, `q' = 11q/14`. -/
public theorem moment_recurrence_6j_algebra (h qL pNum pDen a i t : Nat)
    (hp : 16 * pDen ≤ 11 * pNum) (ht : t ≤ 2 * i)
    (hineq : 14 * pDen * h ≤ 11 * pDen * qL + 11 * pNum * a + 40 * pDen * i + (11 * pNum - 16 * pDen) * t) :
    14 * pDen * h ≤ 11 * pDen * qL + (22 * pNum + 8 * pDen) * (a + i) := by
  have h1 : (11 * pNum - 16 * pDen) * t ≤ (11 * pNum - 16 * pDen) * (2 * i) :=
    Nat.mul_le_mul_left _ ht
  have h2 : 40 * pDen * i + (11 * pNum - 16 * pDen) * (2 * i) = (22 * pNum + 8 * pDen) * i := by
    have hmul : (11 * pNum - 16 * pDen) * (2 * i) = 2 * (11 * pNum - 16 * pDen) * i := by
      rw [← Nat.mul_assoc, Nat.mul_comm (11 * pNum - 16 * pDen) 2]
    rw [hmul, ← Nat.add_mul]
    congr 1
    omega
  have h3 : 11 * pNum * a ≤ (22 * pNum + 8 * pDen) * a :=
    Nat.mul_le_mul_right a (by omega)
  have h4 : (22 * pNum + 8 * pDen) * a + (22 * pNum + 8 * pDen) * i =
      (22 * pNum + 8 * pDen) * (a + i) := (Nat.mul_add _ a i).symm
  omega

/-- Exact `j = 1` boosted `d = 6` saving from `(p_0, q_0) = (8, 1/4)`:
    `(p_1, q_1) = (92/7, 11/56)`, yielding `ε_3 = (5/19 - 11/56) / (92/7 - 3 + 5/19) = 71/11072`
    and `4 - ε_3 = 44217/11072`. -/
public theorem moment_step1_c6_44217_11072 :
    11 * 8 + 4 = 92 ∧ 14 * 4 = 56 ∧
    11072 * (5 * 56 - 11 * 19) = 71 * (8 * (71 * 19 + 5 * 7)) ∧
    4 * 11072 - 71 = 44217 := by
  omega

/-- Elementary 4-term zero-sum elimination: `3 J + H_Z ≤ 10 h` and `J ≤ h + H_Z + 2 i`
    imply `4 J ≤ 11 h + 2 i`. -/
public theorem elementary_4j_list_algebra (J h hZ i : Nat)
    (h1 : 3 * J + hZ ≤ 10 * h) (h2 : J ≤ h + hZ + 2 * i) :
    4 * J ≤ 11 * h + 2 * i := by
  omega

/-- Cleared-denominator integer algebra of the elementary `4J ≤ 11h + 2i` moment-boosting step
    for any rational `p = pNum / pDen ≥ 2`, yielding `p' = (8p + 2)/5`, `q' = 4q/5`. -/
public theorem moment_recurrence_4j_algebra (h qL pNum pDen a i t : Nat)
    (hp : 2 * pDen ≤ pNum) (ht : t ≤ 2 * i)
    (hineq : 5 * pDen * h ≤ 4 * pDen * qL + 4 * pNum * a + 18 * pDen * i + (4 * pNum - 8 * pDen) * t) :
    5 * pDen * h ≤ 4 * pDen * qL + (8 * pNum + 2 * pDen) * (a + i) := by
  have h1 : (4 * pNum - 8 * pDen) * t ≤ (4 * pNum - 8 * pDen) * (2 * i) :=
    Nat.mul_le_mul_left _ ht
  have h2 : 18 * pDen * i + (4 * pNum - 8 * pDen) * (2 * i) = (8 * pNum + 2 * pDen) * i := by
    have hmul : (4 * pNum - 8 * pDen) * (2 * i) = 2 * (4 * pNum - 8 * pDen) * i := by
      rw [← Nat.mul_assoc, Nat.mul_comm (4 * pNum - 8 * pDen) 2]
    rw [hmul, ← Nat.add_mul]
    congr 1
    omega
  have h3 : 4 * pNum * a ≤ (8 * pNum + 2 * pDen) * a :=
    Nat.mul_le_mul_right a (by omega)
  have h4 : (8 * pNum + 2 * pDen) * a + (8 * pNum + 2 * pDen) * i =
      (8 * pNum + 2 * pDen) * (a + i) := (Nat.mul_add _ a i).symm
  omega

end LiftedGhzCubes
