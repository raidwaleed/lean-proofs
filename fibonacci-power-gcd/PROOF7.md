# Seventh powers: the gcd of all sums of k consecutive G_n^7

Status: **proved, and machine-checked** in `SeventhPowersGcd.lean`.
- Toolchain: Lean 4.33.1, Mathlib `0df444a3…`.
- `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, no `native_decide`, 0 warnings.

The polynomial certificates used in the file come from `checks/certs7.py`. The proof follows PROOF5.md step for step; only the differences are written out here.

## Statement

With g = F(k) or L(k) (Guyer–Mbirika), for every k:

- 𝓕⁷(k) = F(k) · 7^[16|k] / (2^[6|k] · 11^[10|k] · 29^[14|k])   [`fib_seventh_gcd`]
- 𝓛⁷(k) = L(k) · 7^[16|k] / (2^[6|k] · 11^[10|k] · 29^[14|k])   [`luc_seventh_gcd`]

The divisions are exact [`fib_seventh_exact`, `luc_seventh_exact`]. Here 16, 10 and 14 are the
periods of F and of L modulo 7, 11 and 29, so the factors read 7^[7|g], 11^[11|g], 29^[29|g].

The brute-force check of the exact right-hand sides for k ≤ 300 is in `checks/p7_statement_check.out`.
This is the p = 7 row of PROOF_ODD.md §6: loss primes 2, 11, 29; gain 7.

## Ingredients (as in PROOF5.md, with these data)

- **Sum identity** [`sum_seventh`]. c_7 = 638 = 2·11·29, and
  Ψ_7 = −777x⁷ − 210x⁶y + 714x⁵y² + 1155x⁴y³ − 700x³y⁴ − 945x²y⁵ + 763xy⁶ − 139y⁷.
  Then Ψ(y, x+y) − Ψ(x, y) = 638x⁷ and 638·W(0) = Ψ(G_k, G_{k+1}) − Ψ(G_0, G_1).
- **Gradient at Y.**
  - F: (763, −973). L: (−305753, 54579).
  - Both entries are odd (this gives Lemma 7 at 2).
  - Every coefficient of ∇Ψ_7 is divisible by 7 (this gives the gain at 7).
  - det_Y = g_x c_y − g_y c_x is 553 = 7·79 (F) and 272895 = 3·5·7·23·113 (L). Both are prime to
    11 and 29, so both of these are losses (template `loss_adic`, the p = 5 `eleven_adic` with
    638 = r·s).
- **Coefficient argument** [`coef`]. With D_n for n = 0..7:
  120D_0 − 14651D_1 − 12480D_2 + 31200D_3 + 15600D_4 − 4160D_5 − 312D_6 + 15D_7
  = 10920·(x x'⁶ − y y'⁶), where 10920 = 2³·3·5·7·13.
  - This covers every prime except 2, 3, 5, 7, 13.
  - The endgame uses x'⁷ ≡ 1 and x x'⁶ ≡ y y'⁶, with x'⁶ − 1 = (x'² − 1)(x'⁴ + x'² + 1).
- **Primes 2, 3, 5, 13.** gcd(7, q − 1) = 1, so x ↦ x⁷ is injective mod q and Q_7(y, ·) has no
  root mod q when q ∤ y (checked by `decide` over ZMod q) [`V_unit`]. So these primes behave like
  generic primes (no change), and 2 is then handled by Lemmas 7 and 8 exactly as before.
- **Prime 7: the gain** [`V7`, `windows_seven`]. Q_7(y, z) ≡ z⁶ (mod 7) and Q_7(y, 7t) = 7·R(y, t)
  with R ≡ y⁶ (mod 7). This gives Windows(7^e) ⟺ 7 | g ∧ 7^{e−1} | g.

## Assembly

`pp_main` does one case per special prime (2, 11, 29, 7, other). `loss_case` is shared by 11 and
29. `nat_main` passes from prime powers to every divisor d.
