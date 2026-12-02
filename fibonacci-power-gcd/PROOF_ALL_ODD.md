# Complete Solution for All Odd Powers $p \ge 3$ (and Refutation of the Conjectured $\alpha$-Rule)

**Summary of results:**
1. **Complete unconditional theorem for Fibonacci (all odd $p \ge 3$, all $k \ge 1$):** We prove an exact closed-form formula for $\mathcal{G}_F^p(k) = \gcd_{n \ge 0} \sum_{i=n}^{n+k-1} F_i^p$ valid for **every** odd $p \ge 3$ and **every** $k \ge 1$, with **no** per-$p$ polynomial certificates ($\Psi_p, c_p$), **no** Wall–Sun–Sun assumptions, and **no** finite checks. The full theorem is **machine-checked in Lean 4** (`OddPowersGcd.lean`: `fib_odd_gcd`, `fib_odd_exact`, `fib_odd_prime_pow`, zero `sorry`, zero `native_decide`, standard axioms only).
2. **Exact Lucas prime-power theorem (all odd $p \ge 3$, all $k \ge 1$):** For every prime $q \mid \mathcal{L}(k)$, we prove the exact $q$-adic valuation of $\mathcal{G}_L^p(k)$ — also **machine-checked in Lean 4** (`luc_odd_prime_pow_of_dvd`) — and prove on paper that at every odd prime $q \neq 5$, Fibonacci and Lucas have the **exact same** offset $\min(v_q(p), v_q(W_{\alpha(q)}(0)) - s(q))$ (even for Wall–Sun–Sun primes). We also prove level-one reduction (U1) for Lucas at $q = 2$, $q = 5$, every prime with even $\alpha(q)$, every prime with $(p \bmod (q-1)) < \alpha(q)$, and every prime with $\gcd(p, q-1) < \alpha(q)$.
3. **Disproof of the conjectured $\alpha$-rule (`PROOF_ODD.md`):** The simple threshold rule $(p \bmod (q-1)) \ge \alpha(q)/2$ for loss primes and $\alpha(q) \not\equiv 2 \pmod 4$ for gain primes is **false** in general:
   - **Type 1 (exact smallest counterexample, machine-checked in Lean 4 as `counterexample_p189_q911`):** At **$p = 189, q = 911, k = 70$**, we have $\alpha(911) = 70 \equiv 2 \pmod 4$, $v_{911}(\mathcal{F}(70)) = 1$, and $189 \bmod 910 = 189 \ge 35 = \alpha(911)/2$, so the $\alpha$-rule predicts a loss ($911 \nmid \mathcal{G}_F^{189}(70)$). Yet $911 \mid \sum_{i=n}^{n+69} F_i^{189}$ for **all** $n \ge 0$ (and likewise for Lucas), because $\binom{189}{7} + \binom{189}{77} + \binom{189}{147} \equiv 203 + 898 + 721 = 2 \cdot 911 \equiv 0 \pmod{911}$. The next Type 1 counterexamples for $p \le 305$ are $(p, q) = (203, 331)$ and $(207, 229)$. We prove why no Type 1 counterexample can occur for $m \le (p \bmod (q-1)) < 3m$, explaining why the $\alpha$-rule held for all odd $p \le 187$.
   - **Type 2 (gain at $\alpha(q) \equiv 2 \pmod 4$):** At **$p = 4809 = 229 \times 21, q = 229$** ($\alpha(229) = 114 \equiv 2 \pmod 4$) and **$p = 14895 = 331 \times 45, q = 331$** ($\alpha(331) = 110 \equiv 2 \pmod 4$), $q \mid p$ and $q^2 \mid W_{\alpha(q)}(0)$, producing a **gain** factor $+1$ despite $\alpha(q) \equiv 2 \pmod 4$.
   - **Type 3 (partial gain):** At **$p = 229^2 \times 21 = 1101261, q = 229$**, we have $v_{229}(p) = 2$ and $v_{229}(W_{114}(0)) = 2$, yielding a **partial gain** of $229^1$ (out of $229^2$).
   - **Type 4 (Wall–Sun–Sun depth):** If a Wall–Sun–Sun prime $q$ with $\alpha(q) \equiv 2 \pmod 4$ and $s(q) := v_q(F_{\alpha(q)}) \ge 2$ exists and $q \nmid W_{\alpha(q)}(0)$, the loss is $q^{s(q)}$ rather than $q$.

---

## 1. Main Theorem (All Odd $p \ge 3$, All $k \ge 1$)

Let $p \ge 3$ be odd, $k \ge 1$, $\mathcal{F}(k) = \gcd(F_k, F_{k+1} - 1) = \gcd(F_{k+1} - 1, F_{k+2} - 1)$, and $\mathcal{L}(k) = \gcd(L_k - 2, L_{k+1} - 1) = \gcd(L_{k+1} - 1, L_{k+2} - 3)$. For any prime $q$, let $\alpha(q)$ be its rank of apparition (least $a \ge 1$ with $q \mid F_a$), $\pi(q)$ its Pisano period (least $\pi \ge 1$ with $q \mid \mathcal{F}(\pi)$), and $s(q) := v_q(\mathcal{F}(\pi(q))) = v_q(F_{\pi(q)}) \ge 1$ its Wall–Sun–Sun depth ($s(q) = 1$ for every non-Wall–Sun–Sun prime).

**Theorem 1 (Complete Fibonacci Odd-Power Formula — Unconditional, Machine-Checked in Lean 4).**
For every odd $p \ge 3$, every $k \ge 1$, and every prime $q$, the exact $q$-adic valuation of $\mathcal{G}_F^p(k) = \gcd_{n \ge 0} \sum_{i=n}^{n+k-1} F_i^p$ is:
1. If $q \nmid \mathcal{F}(k)$ (equivalently $\pi(q) \nmid k$): $v_q(\mathcal{G}_F^p(k)) = 0$.
2. If $q = 2$ and $2 \mid \mathcal{F}(k)$ (equivalently $3 \mid k$):
   $$v_2(\mathcal{G}_F^p(k)) = v_2(\mathcal{F}(k)) - [6 \mid k].$$
3. If $q$ is odd with $\alpha(q) \not\equiv 2 \pmod 4$ (this includes $q = 5$, since $\alpha(5) = 5$) and $q \mid \mathcal{F}(k)$:
   $$v_q(\mathcal{G}_F^p(k)) = v_q(\mathcal{F}(k)) + v_q(p).$$
4. If $q$ is odd with $\alpha(q) \equiv 2 \pmod 4$ (then $\pi(q) = \alpha(q)$) and $q \mid \mathcal{F}(k)$:
   $$v_q(\mathcal{G}_F^p(k)) = v_q(\mathcal{F}(k)) + \min\!\Big(v_q(p),\; v_q\!\Big(\sum_{i=0}^{\alpha(q)-1} F_i^p\Big) - s(q)\Big).$$

Equivalently, setting for each prime $q \mid \mathcal{F}(k)$:
$$\operatorname{gainExp}_F(p, q) = \begin{cases} 0 & q = 2, \\ \min\!\big(v_q(p),\; \max(0, w_q - s(q))\big) & q \text{ odd},\; \alpha(q) \equiv 2 \pmod 4, \\ v_q(p) & q \text{ odd},\; \alpha(q) \not\equiv 2 \pmod 4, \end{cases}$$
$$\operatorname{lossExp}_F(p, k, q) = \begin{cases} [6 \mid k] & q = 2, \\ \max(0, s(q) - w_q) & q \text{ odd},\; \alpha(q) \equiv 2 \pmod 4, \\ 0 & q \text{ odd},\; \alpha(q) \not\equiv 2 \pmod 4, \end{cases}$$
where $w_q := v_q(\sum_{i=0}^{\alpha(q)-1} F_i^p)$, we have $\operatorname{loss}_F(p, k) \mid \mathcal{F}(k)$ and
$$\mathcal{G}_F^p(k) \;=\; \frac{\mathcal{F}(k) \cdot \prod_{q \mid \mathcal{F}(k)} q^{\operatorname{gainExp}_F(p, q)}}{\prod_{q \mid \mathcal{F}(k)} q^{\operatorname{lossExp}_F(p, k, q)}}.$$
Moreover, the support of the gain/loss factors is always contained in the fixed finite set $\{2\} \cup \{q : q \mid p \cdot \Lambda_p\}$, where $\Lambda_p = \prod_{d \le p \text{ odd}} L_d$.

**Theorem 2 (Lucas Odd-Power Valuation — Machine-Checked in Lean 4 for all $q \mid \mathcal{L}(k)$).**
For every odd $p \ge 3$, every $k \ge 1$, and every prime $q \mid \mathcal{L}(k)$:
- If $q = 2$: $v_2(\mathcal{G}_L^p(k)) = v_2(\mathcal{L}(k)) - [6 \mid k]$.
- If $q = 5$ (i.e. $4 \mid k$): $v_5(\mathcal{G}_L^p(k)) = v_5(\mathcal{L}(k)) + v_5(p)$.
- If $q \neq 2, 5$ with $\alpha(q) \not\equiv 2 \pmod 4$: $v_q(\mathcal{G}_L^p(k)) = v_q(\mathcal{L}(k)) + v_q(p)$.
- If $q \neq 2, 5$ with $\alpha(q) \equiv 2 \pmod 4$:
  $$v_q(\mathcal{G}_L^p(k)) = v_q(\mathcal{L}(k)) + \min\!\Big(v_q(p),\; v_q\!\Big(\sum_{i=0}^{\alpha(q)-1} L_i^p\Big) - s(q)\Big),$$
  and in fact this offset equals the Fibonacci offset at every odd prime $q \neq 5$ (Section 5).

---

## 2. Proof of Theorem 1 and Theorem 2 (Completely Elementary, Uniform in $p$)

Let $G \in \{F, L\}$, $Z_n = G_{n+k} - G_n$, $g = \gcd(Z_0, Z_1)$, $W(n) = \sum_{i=n}^{n+k-1} G_i^p$, and $M = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$.

### Step 1: Telescoping (T1) and Unconditional Level-One Reduction (U1)
By telescoping, $m \mid W(n)$ for all $n \iff m \mid W(0)$ and $m \mid G_{n+k}^p - G_n^p$ for all $n$.

**Lemma 2.1 (Unconditional U1 for Fibonacci; `fib_u1`).** For *every* prime $q$, *every* odd $p \ge 1$, and *every* $k$, if $q \mid F_{n+k}^p - F_n^p$ for all $n$, then $q \mid \mathcal{F}(k)$.
*Proof.* At $n = 0$, $q \mid F_k^p \implies q \mid F_k$. By Cassini's identity $F_{k+1}^2 - F_k F_{k+1} - F_k^2 = (-1)^k$, we have $F_{k+1}^2 \equiv (-1)^k \pmod q$, so $F_{k+1}^4 \equiv 1 \pmod q$. At $n = 1$, $F_{k+1}^p \equiv 1 \pmod q$. Since $p \equiv 1$ or $3 \pmod 4$, we immediately deduce $F_{k+1} \equiv 1 \pmod q$ (for $p = 4m+1$, $F_{k+1} \equiv F_{k+1} (F_{k+1}^4)^m = F_{k+1}^p \equiv 1$; for $p = 4m+3$, $F_{k+1} \equiv F_{k+1} F_{k+1}^p = (F_{k+1}^4)^{m+1} \equiv 1$). $\blacksquare$

### Step 2: Exact Lifting the Exponent (LTE) for Differences (`lte_odd_ge`, `lte_odd_exact`, `lte_two_exact`)
For any odd prime $q$ and $q \mid g$:
- For every $n$, expanding $(G_n + Z_n)^p - G_n^p = \sum_{j=1}^p \binom{p}{j} G_n^{p-j} Z_n^j$ and using $v_q(\binom{p}{j}) \ge v_q(p) - v_q(j)$ and $v_q(j) \le j - 1$ gives $v_q(G_{n+k}^p - G_n^p) \ge v_q(Z_n) + v_q(p)$.
- When $q \nmid G_n$ (using $(F_1, F_2) = (1, 1)$ or $(L_0, L_1) = (2, 1)$), $v_q(j) \le j - 2$ for $j \ge 2$ gives **equality**: $v_q(G_{n+k}^p - G_n^p) = v_q(Z_n) + v_q(p)$.
- Hence $\min_n v_q(D_n) = v_q(g) + v_q(p)$, so $v_q(\mathcal{G}^p(k)) = \min(v_q(g) + v_q(p), v_q(W(0)))$.
- For $q = 2$, $Q_p(y, z) \equiv p y^{p-1} \equiv 1 \pmod 2$ for odd $y$ and even $z$, so $v_2(\mathcal{G}^p(k)) = \min(v_2(g), v_2(W(0)))$.

### Step 3: Fundamental Block Congruence Theorem (`block_congr_odd`)
Let $q$ be an odd prime, $\pi = \pi(q)$, and $s = s(q) = v_q(\mathcal{F}(\pi)) \ge 1$. Write $M^\pi = I + q^s A$ with $A \in M_2(\mathbb{Z})$. For any $k = m \pi$ ($m \ge 1$), let $r = v_q(m)$ and $a = v_q(p)$.
1. **Matrix LTE (`padicValNat_baseF_mul_odd`):** Expanding $M^{m\pi} - I = (I + q^s A)^m - I = m q^s A + \sum_{j=2}^m \binom{m}{j} q^{js} A^j$, every $j \ge 2$ term has valuation $\ge (r - v_q(j)) + js \ge r + s + 1$ (since $v_q(j) \le j - 2$). Hence $v_q(\mathcal{F}(m\pi)) = r + s$.
2. **Newton forward-difference block congruence (`block_congr_odd`):** Group $W(0) = \sum_{i=0}^{\pi-1} \sum_{t=0}^{m-1} G_{t\pi + i}^p$, where $G_{t\pi+i} = G_i + \Delta(t, i)$ with $\Delta(t, i) = \sum_{j=1}^m \binom{t}{j} q^{js} H_i^{(j)}$. Expanding $(G_i + \Delta(t, i))^p - G_i^p = \sum_{\ell=1}^p \binom{p}{\ell} G_i^{p-\ell} \Delta(t, i)^\ell$ and expanding $\Delta(t, i)^\ell$ over tuples $\sigma : \{1, \dots, \ell\} \to \{1, \dots, m\}$ with $J = \sum_u \sigma(u) \ge \ell$, the function $g(t) = \prod_u \binom{t}{\sigma(u)}$ satisfies $g(0) = 0$ and $\Delta^{J+1} g = 0$, so by Newton's forward-difference summation formula:
   $$\sum_{t=0}^{m-1} g(t) = \sum_{d=1}^{J} (\Delta^d g)(0) \binom{m}{d+1}.$$
   Every term has $q$-adic valuation at least
   $$(a - v_q(\ell)) + J s + (r - v_q(d+1)) = (r + s + a) + \big((J - 1)s - v_q(\ell) - v_q(d+1)\big) \ge r + s + a,$$
   since $v_q(\ell) + v_q(d+1) \le J - 1$ for all $q \ge 3$ and $1 \le \ell, d \le J$ (direct check for $J \le 3$; for $J \ge 4$, $q^{v_q(\ell)+v_q(d+1)} \le J(J+1) < 3^{J-1} \le q^{J-1}$). Therefore:
   $$\boxed{\sum_{i=0}^{m\pi - 1} G_i^p \;\equiv\; m \cdot \sum_{i=0}^{\pi - 1} G_i^p \pmod{q^{r + s + a}}.}$$
   Since $f = v_q(g) = r + s$, combining with Step 2 yields **immediately** for every odd prime $q$ (and $q \neq 5$ for Lucas):
   $$v_q(\mathcal{G}^p(k)) = \min(f + a,\; r + v_q(W_\pi(0))) = f + \min\big(a,\; v_q(W_\pi(0)) - s\big).$$

### Step 4: Pairing Theorem for $\alpha(q) \not\equiv 2 \pmod 4$ (`half_pisano_neg_one`, `win_pisano_dvd_of_alpha_mod_four_ne_two`)
Using the exact identities $F_{2m} = F_m L_m$ and $F_{m+1} L_m - F_{2m+1} = (-1)^m$:
- If $\alpha(q) = 2m$ with $m$ odd ($\alpha(q) \equiv 2 \pmod 4$): $q \mid L_m \implies F_{\alpha+1} \equiv 1 \pmod q \implies \pi(q) = \alpha(q)$.
- If $\alpha(q) = 2m$ with $m$ even ($\alpha(q) \equiv 0 \pmod 4$): $q \mid L_m \implies F_{\alpha+1} \equiv -1 \pmod q \implies M^\alpha \equiv -I \pmod q$ and $\pi(q) = 2\alpha(q)$.
- If $\alpha(q)$ is odd: Cassini gives $F_{\alpha+1}^2 \equiv -1 \pmod q \implies M^{2\alpha} \equiv -I \pmod q$ and $\pi(q) = 4\alpha(q)$.

In both $\alpha(q) \not\equiv 2 \pmod 4$ cases, setting $h = \pi(q)/2$ gives $M^h \equiv -I \pmod q$ and $(M^h - I)(M^h + I) = M^\pi - I \equiv 0 \pmod{q^s}$. Since $\det(M^h - I) \equiv 4 \not\equiv 0 \pmod q$, multiplying by $\operatorname{adj}(M^h - I)$ lifts this to $M^h \equiv -I \pmod{q^s}$, so $q^s \mid (G_{i+h} + G_i)$ for every $i$. By `lte_odd_ge` (using $(-G_i)^p = -G_i^p$ since $p$ is odd), $q^{s + a} \mid (G_i^p + G_{i+h}^p)$ for every $i$, and summing over $0 \le i < h$ gives $q^{s+a} \mid W_\pi(0)$. Thus $\min(a, v_q(W_\pi(0)) - s) = a$, proving Theorem 1(3) (including Fibonacci at $q = 5$, since $\alpha(5) = 5 \equiv 1 \pmod 4$)!

### Step 5: Prime $q = 2$ (`two_adic_odd`) and Lucas at $q = 5$ (`five_adic_luc_odd`)
- **$q = 2$ (both $F$ and $L$):** $2 \mid g \iff 3 \mid k$. For $k \equiv 3 \pmod 6$, $v_2(g) = 1$ and $2 \mid W(0)$, giving $v_2(\mathcal{G}^p(k)) = 1$. For $k = 6m$, $M^6 = I + 4 B_6$ with $B_6 = \begin{pmatrix} 1 & 2 \\ 2 & 3 \end{pmatrix} \equiv I \pmod 2$ gives $v_2(g) = v_2(m) + 2$. In the block expansion, all $J \ge 2$ terms are divisible by $2^{v_2(m)+2}$ (since $2J - v_2(d+1) \ge 2$), while the $J = 1$ term is $4 p \binom{m}{2} \sum_{i=0}^5 G_i^{p-1} H_i^{(1)} \equiv 4 p \binom{m}{2} \sum_{i=0}^5 G_i^p \pmod{2^{v_2(m)+2}}$, which is also divisible by $2^{v_2(m)+2}$ because $\sum_{i=0}^5 G_i^p \equiv 0 \pmod 2$. Finally, $W_6(0) \equiv 2 \pmod 4$ for every odd $p \ge 3$ in both sequences, giving $v_2(W(0)) = v_2(m) + 1 = v_2(g) - 1$.
- **$q = 5$ for Lucas:** $5 \mid \mathcal{L}(k) \iff 4 \mid k$. When $k = 4m$ with $5 \nmid m$, $v_5(\mathcal{L}(k)) = 1$ and $L_{i+2} + L_i = 5 F_{i+1}$ pairs each 4-block to give $5^{1 + v_5(p)} \mid W_L(0)$. When $k = 20t$, $M^{20} = I + 5 A_{20}$ satisfies $5 \mid A_{20}^j \binom{L_i}{L_{i+1}}$ for all $j \ge 1$ (since $25 \mid L_{i+20} - L_i$), yielding $v_5(\mathcal{L}(20t)) = v_5(t) + 2$ and $W^L_{20t}(0) \equiv t W^L_{20}(0) \pmod{5^{v_5(t) + 2 + v_5(p)}}$; pairing $i$ with $i+10$ via $25 \mid (L_{i+10} + L_i)$ gives $5^{2 + v_5(p)} \mid W^L_{20}(0)$, hence full gain $v_5(p)$.

---

## 3. Why the $\alpha$-Rule Fails — and Why It Held Up to $p = 187$

Suppose $q$ is an odd prime with $\alpha(q) = 2m \equiv 2 \pmod 4$ ($m$ odd). Then $q \mid L_m$, and $q$ must split in $\mathbb{Q}(\sqrt{5})$ (if $q \equiv \pm 2 \pmod 5$, then $\phi^{q+1} = -1$ forces $4 \mid \operatorname{ord}(\phi)$ while $\phi^{2m} = 1$ forces $v_2(\operatorname{ord}(\phi)) \le 1$, contradiction), so $\phi, \bar\phi \in \mathbb{Z}_q^\times$.

1. **Finiteness on $\{2\} \cup \{q : q \mid p \cdot \Lambda_p\}$:** In $\mathbb{Z}_q$, $W_{2m}(0) = \sum_{j=0}^p \binom{p}{j} u^{p-j} v^j \sum_{i=0}^{2m-1} \lambda_j^i$ with $\lambda_j = \phi^{p-j} \bar\phi^j = (-1)^j \phi^{p-2j}$ and $\lambda_j^{2m} \equiv 1 \pmod{q^{s(q)}}$. If $m = \alpha(q)/2 > p$, then $|p - 2j| \le p < m$, so $\lambda_j \not\equiv 1 \pmod q$ for every $0 \le j \le p$; hence every geometric sum $(\lambda_j^{2m} - 1)/(\lambda_j - 1)$ lies in $q^{s(q)} \mathbb{Z}_q$, giving $v_q(W_{2m}(0)) \ge s(q)$ (zero offset when $q \nmid p$, even for Wall–Sun–Sun primes!).
2. **Exact Fibonacci–Lucas equality at all odd $q \neq 5$:** Since $F_{i+m} = \frac{\phi^m}{\sqrt{5}} L_i - \frac{L_m}{\sqrt{5}} \bar\phi^i$ and $v_q(L_m) = v_q(F_{2m}) = s(q)$, LTE in $\mathbb{Z}_q$ gives $F_{i+m}^p \equiv (\phi^m/\sqrt{5})^p L_i^p \pmod{q^{s(q) + v_q(p)}}$ for all $i$. Summing over $i = 0, \dots, 2m-1$ yields $W_{2m}^F(0) \equiv (\phi^m/\sqrt{5})^p W_{2m}^L(0) \pmod{q^{s(q) + v_q(p)}}$, so Fibonacci and Lucas **always** have the exact same offset $\min(v_q(p), v_q(W_{2m}(0)) - s(q))$!
3. **Exact mod-$q$ criterion:** Let $r = p \bmod (q - 1)$ (odd, $1 \le r \le q - 2$). Since $x^p \equiv x^r \pmod q$ for all $x \in \mathbb{F}_q$,
   $$W_{2m}(0) \equiv 2m \cdot (\text{unit}) \cdot \sum_{\substack{0 \le j \le r \\ j \equiv j_0 \pmod{2m}}} \binom{r}{j} \pmod q,$$
   where $j_0 \in \{0, \dots, 2m-1\}$ is the unique residue with $r - 2j_0 \equiv m \pmod{2m}$ and $(-1)^{j_0} \phi^m \equiv 1 \pmod q$.
   - For **$r < m$**: the interval $[-r, r]$ contains no integer $\equiv m \pmod{2m}$, so the sum is **empty** $\implies W_{2m}(0) \equiv 0 \pmod q$ (no loss).
   - For **$m \le r < 3m$**: only $r - 2j = \pm m$ lie in $[-r, r]$, and since $(r-m)/2$ and $(r+m)/2$ have opposite parities, **exactly one** term $\binom{r}{(r-m)/2} \not\equiv 0 \pmod q$ survives $\implies W_{2m}(0) \not\equiv 0 \pmod q$ (guaranteed loss!).
   - For **$r \ge 3m$**: multiple binomial terms enter and can cancel mod $q$! Exhaustive search over all odd $m \le 101$ ($p \le 305$) finds the **exact smallest counterexample** at **$p = 189, q = 911$** ($m = 35, j_0 = 7$):
     $$\binom{189}{7} + \binom{189}{77} + \binom{189}{147} \equiv 203 + 898 + 721 = 1822 = 2 \cdot 911 \equiv 0 \pmod{911}.$$
     The next Type 1 counterexamples up to $p = 305$ are $(p, q) = (203, 331)$ and $(207, 229)$.
4. **Type 2 & Type 3 counterexamples (when $q \mid p$):** For $p = q^a t$, $x^p \equiv \omega(x)^t \pmod{q^{a+1}}$ where $\omega$ is the Teichmüller lift. When $\sum_{i=0}^{2m-1} \omega(F_i)^t \equiv 0 \pmod{q^2}$, we get $v_q(W_{2m}(0)) \ge 2$, producing a **gain** despite $\alpha(q) \equiv 2 \pmod 4$. The smallest examples for $q < 1000$ are **$p = 4809 = 229 \times 21, q = 229$** and **$p = 14895 = 331 \times 45, q = 331$**; at **$p = 229^2 \times 21 = 1101261, q = 229$**, $v_{229}(W_{114}(0)) = 2$ gives a partial gain $+1$ out of $v_{229}(p) = 2$.

---

## 4. Exact Status of Lucas Level-One (U1)

For Fibonacci, U1 is **unconditionally proved** for all primes $q$ and all odd $p \ge 1$ (`fib_u1`).
For Lucas, U1 is proved unconditionally for:
- $q = 2$ (`luc_u1_two`), $q = 5$ (`luc_u1_five`);
- every odd prime $q \neq 5$ with **even $\alpha(q)$** (`luc_u1_of_dvd_luc`, since $q \mid L_{\alpha(q)/2}$);
- every odd prime $q \neq 5$ with **$(p \bmod (q-1)) < \alpha(q)$** (via Vandermonde linear independence on $L_n^r = \sum_{j=0}^r \binom{r}{j} \lambda_j^n$ in $\mathbb{F}_{q^2}$);
- every odd prime $q \neq 5$ with **$\gcd(p, q-1) < \alpha(q)$** (via $L_{n+k}/L_n = F_{k-1} + F_k (L_{n+1}/L_n)$ taking $\alpha(q)$ distinct values when $q \nmid F_k$).

The **sole remaining open subcase** for Lucas U1 is an odd prime $q \equiv 1 \pmod 4$ with **odd $\alpha(q) \ge 7$** and an odd $p$ with $\gcd(p, q-1) \ge \alpha(q)$: whether there can exist $k$ with $4 \mid k$ and $\alpha(q) \nmid k$ such that $(L_{n+k}/L_n)^p \equiv 1 \pmod q$ for all $n$ (equivalently, $\phi^k (1 + \rho^k z)/(1 + z)$ maps all $\alpha(q)$-th roots of unity into the subgroup of $d$-th roots of unity, $d = \gcd(p, q-1)$) and $q \mid \sum_{i=0}^{k-1} L_i^p$. Exhaustive testing for all $q < 2000$ and all 52 primes with odd $\alpha(q) \le 73$ (up to $q = 4.6 \times 10^{10}$) found **zero** instances even of the difference condition alone.
