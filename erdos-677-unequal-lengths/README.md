# Coincidences of least common multiples of blocks of consecutive integers of unequal length

**Author:** Raidh Shaaz Waleed (GitHub: raidwaleed)  
**Written with AI assistance (Claude).**  
**Status (2 December 2026): not refereed.** Every statement below is a "candidate, needs independent verification" unless it is marked as published in the literature. The proofs of Lemmas 1–3, the reduction of Theorem 1 and the proof of Theorem 2 were re-checked by hand once, and the Lean file was recompiled, before publication here.

**Files.** `Erdos677Unequal.lean` (Lean 4 / Mathlib, Theorem 2 for $l\le6$ and the known coincidences); `checks/` (the scripts for Theorems 1 and 2 and section 6.3). Names in code font such as `b6`, `c12`, `d1`–`d7`, `e8`, `e10`, `f1`, `f2` refer to working folders of the computation that are **not** part of this repository; results quoted from them are labelled, and only what `checks/` reproduces should be taken as reproducible from here.

## Abstract

Let $M(n,k)=\operatorname{lcm}(n+1,\dots,n+k)$. Erdős asked how many solutions $M(n,k)=M(m,l)$ can have with $m\ge n+k$ and $l>1$, and expected very few. We record (i) a complete classification of the solutions with $l=2$, $k\in\{3,4\}$, obtained by reduction to four elliptic curves and a computer-assisted determination of their integral points; (ii) a proof that no solution exists when the later block is longer, $2\le k<l\le 12$ (and, by hand, for all $l\ge k!$); (iii) the classification of the solutions with $n<k$ in a finite range; and (iv) search data and two polynomial families. The equal-length conjecture $M(n,k)\ne M(m,k)$ ($m\ge n+k$) is **not** advanced by any of this.

## 0. Conventions and status labels

$n,m,k,l$ are integers with $n,m\ge 0$, $k,l\ge1$. $P_k(x)=\prod_{i=1}^k(x+i)$, $M(x,k)=\operatorname{lcm}(x+1,\dots,x+k)$, $\Lambda_N=\operatorname{lcm}(1,\dots,N)$, and the *defect* is $c_k(x)=P_k(x)/M(x,k)$. A solution is called *disjoint* if $m\ge n+k$ (the blocks $(n,n+k]$ and $(m,m+l]$ do not overlap) and *overlapping* otherwise.

Each claim carries one label:

* **[H]** proved by hand; every step also tested numerically.
* **[CC]** proved with a computation whose software is trusted but was not re-derived (PARI/Sage routines); exact integer arithmetic throughout.
* **[EX]** exhaustive exact computation in a stated, finite range.
* **[EM]** empirical, or a heuristic.

## 1. The question and the known coincidences

The problem page (erdosproblems.com/677, pinned copy accessed 2 Dec 2026, last edited 30 Sep 2025) records that Thue–Siegel gives finiteness for fixed $k$ in the equal-length case, asks how many solutions $M(n,k)=M(m,l)$ have when $m\ge n+k$ and $l>1$, and says Erdős expects very few, and none when $l\ge k$. It lists only $M(4,3)=M(13,2)$ and $M(3,4)=M(19,2)$. In the primary source, Erdős, *Math. Mag.* 52 (1979) 67–70, §2 (read as a page scan), the equal-length conjecture is stated first; he then says "more generally" that $M(n;k)\ne M(m;l)$ for $l>k$, $m\ge n+k$; and that for $m\ge n+k$, $l>1$ there are "probably very few" solutions, of which he knows the two above. So the page's "none when $l\ge k$" combines the equal-length conjecture ($l=k$) with Erdős's $l>k$ conjecture. The Thue–Siegel remark traces to Erdős–Straus (1977), *On products of consecutive integers* (venue line not read), for the product equation $tA(n,k)=A(m,k)$; the page also cites Erdős (1979, *Acta Math. Acad. Sci. Hungar.* 33, 71–80, p. 78), Erdős–Graham (1980) and Guy B35. The last two were not accessible to us. Sources: `d6/RESULT.md`.

**Table 1.** All disjoint coincidences with $l\ge2$, $n,m\le3000$, $k,l\le30$ (exact recomputation, working log; also $n\le400$, $k,l\le14$, $m\le 6000$ in `f1/RESULT.md`):

| $(n,k;m,l)$ | common value | where first recorded (as far as found) |
|---|---|---|
| $(4,3;13,2)$ | $210$ | Erdős 1979 |
| $(3,4;19,2)$ | $420$ | Erdős 1979 |
| $(8,4;43,2)$ | $1980$ | forum comment, 2 Apr 2026 (unreviewed); pull request #8441 |
| $(153,3;1363,2)$ | $1\,861\,860$ | same |
| $(2,5;19,2),(1,6;19,2),(0,7;19,2)$ | $420$ | same comment ("padded" copies of $420=20\cdot21=\Lambda_7$) |

"First recorded" means earliest public record found by our searches, not a priority claim. At the time of the check (`f1/RESULT.md`, 2 Dec 2026) the file `ErdosProblems/677.lean` in google-deepmind/formal-conjectures contained only the two Erdős identities (by `decide`) and the equal-length statement with a TODO line; an open pull request (#8441) adds $(8,4;43,2)$ and $(153,3;1363,2)$, a statement for $l\ge k$, and a finiteness statement. No source we found states a count, a bound, or a classification for any pair $(k,l)$ other than the cases below.

## 2. Three elementary lemmas

**Lemma 1 [H] (known; both parts are used in `b6`, `d4`, `f2` and are standard, so no novelty is claimed; see section 7).** (a) $c_b(x)$ divides $(b-1)!$. (b) $c_b(x)$ depends only on $x \bmod \Lambda_b$.

*Proof.* Fix a prime $p$; let $N_j$ be the number of multiples of $p^j$ among $x+1,\dots,x+b$ and $e=\max_i v_p(x+i)$. Then $v_p(P_b(x))=\sum_{j\ge1}N_j$, $v_p(M(x,b))=e$, and $N_j\ge1$ exactly for $j\le e$, so $v_p(c_b(x))=\sum_{j\le e}(N_j-1)$. Since $N_j\le\lceil b/p^j\rceil=\lfloor (b-1)/p^j\rfloor+1$, we get $v_p(c_b(x))\le\sum_{j\ge1}\lfloor (b-1)/p^j\rfloor=v_p((b-1)!)$. For (b): if $p^j\ge b$ at most one multiple occurs, so $N_j-1=0$ for $j\le e$; if $p^j<b$ then $N_j\ge1$ automatically (so $j\le e$) and $N_j$ depends only on $x\bmod p^j$. Hence $v_p(c_b(x))=\sum_{p^j<b}(N_j-1)$ depends only on $x$ modulo the prime powers below $b$, which divide $\Lambda_b$. $\square$

Tested: $c_b(x)=c_b(x \bmod \Lambda_b)$ at 200 random $x<10^{12}$ for each $b\le12$; every defect divides $(b-1)!$ and the maximum equals $(b-1)!$; the modulus $\Lambda_b/2$ is *not* a period for $b\in\{3,5,6,7,9,10,11,12\}$ (so the test can fail) (working log).

**Lemma 2 [H].** $c_3(n)=1$ for $n$ even, $2$ for $n$ odd. $c_4(n)=6$ if $n\equiv2\pmod 3$, and $2$ otherwise.

*Proof.* For $k=3$: only $p=2$ matters; for $n$ odd, $n+1,n+3$ are even, one of them $\equiv2\pmod4$, so the defect is $2^1$; $p=3$ divides exactly one term. For $k=4$: the two even terms have valuations $1$ and $a\ge2$, defect $2^1$; two multiples of 3 occur iff $n\equiv 2\pmod 3$ (terms $n+1$ and $n+4$, which differ by 3, so one of them has $v_3=1$ and the defect is $3^{\min v_3}=3$); primes $\ge5$ divide at most one term. $\square$ Checked for all $n<20000$ (working log); a wrong residue rule is detected (1333 violations on $n<2000$).

**Lemma 3 [H].** If $0\le n\le k$ then $M(n,k)=\Lambda_{n+k}$.

*Proof.* Every term of the block is $\le n+k$, so $M(n,k)\mid\Lambda_{n+k}$. Conversely let $j\le n+k$. If $j\le k$, some term of any $k$ consecutive integers is a multiple of $j$; if $j>k\ge n$, then $j\in(n,n+k]$ is itself a term. $\square$

## 3. Theorem 1: the cases $(k,l)=(3,2)$ and $(4,2)$

**Theorem 1 (candidate).** Let $n,m\ge0$, $m\ge n+k$. For $k=3$, $M(n,3)=M(m,2)$ iff $(n,m)\in\{(4,13),(153,1363)\}$. For $k=4$, $M(n,4)=M(m,2)$ iff $(n,m)\in\{(3,19),(8,43)\}$. Status: the sub-case $k=3$, $n$ even is Mordell (1963) [published]; the other three sub-cases are **[CC]**.

**Reduction [H].** Put $W=2m+3$, so $M(m,2)=(m+1)(m+2)=(W^2-1)/4$.

* $k=3$, $n$ even: $M(n,3)=P_3(n)$. With $y=n+2$, $Y=m+1$: $Y^2+Y=y^3-y$. This is the curve $E_{3,\rm ev}$: $Y^2+Y=y^3-y$ (LMFDB 37.a1).
* $k=3$, $n$ odd: $2(m+1)(m+2)=y^3-y$, i.e. $W^2=2y^3-2y+1$; with $X=2y$, $Y=2W$: $E_{3,\rm od}$: $Y^2=X^3-4X+4$ (88.a1). Only points with $X\equiv2\pmod4$ are needed (a superset of points, none missed).
* $k=4$: $P_4(n)=V^2-1$ with $V=n^2+5n+5=(u^2-5)/4$, $u=2n+5$. By Lemma 2, $4(V^2-1)=c(W^2-1)$ gives $W^2=2V^2-1$ ($c=2$) or $3W^2=2V^2+1$ ($c=6$). Substituting $V=(u^2-5)/4$ gives $8W^2=u^4-10u^2+17$ ($c=2$) and $24W^2=u^4-10u^2+33$ ($c=6$); multiplying by $8u^2$ resp. $216u^2$ gives the curves
  $E_{4,2}$: $Y^2=S^3-20S^2+68S$, $S=2u^2$, $Y=8Wu$ (LMFDB 1088.a1 after $S=x+7$);
  $E_{4,6}$: $Y^2=S^3-60S^2+1188S$, $S=6u^2$, $Y=72Wu$ (6336.a2 after $S=x+20$).
  (Cremona labels 1088j2 and 6336v2; the shifts give the minimal models $[0,1,0,-65,-161]$ and $[0,0,0,-12,7760]$, recomputed with Sage by the reviewer; the LMFDB labels are as matched by `d7` against pinned LMFDB pages.)
  The maps $(n,m)\mapsto(S,Y)$ are integer polynomial maps, so solutions give integral points on exactly these models. The identities were verified at 41 rational values of $u$ (degree $\le6$ in $u$, hence a proof) (`checks/thm1_mapback.py`).

**Computation [CC].** For each curve we determined rank, a basis of the Mordell–Weil group and all integral points.

| curve | rank | basis | regulator | integral $x$-values ($\pm y$) | #pts |
|---|---|---|---|---|---|
| $E_{3,\rm ev}$ (37.a1) | 1 | $(0,-1)$ | 0.0511114 | $-1,0,1,2,6$ | 10 |
| $E_{3,\rm od}$ (88.a1) | 1 | $(2,-2)$ | 0.0402644 | $-2,0,1,2,6,8,310$ | 14 |
| $E_{4,2}$ (1088.a1) | 2 | $(2,8),(18,24)$ | 0.531666 | $0,1,2,4,16,17,18,34,50,68,242,612,1666$ | 25 |
| $E_{4,6}$ (6336.a2) | 2 | $(54,216),(6,-72)$ | 0.559432 | $0,6,9,16,22,33,36,54,64,132,198,294,2646,4752$ | 27 |

Ranks come from PARI `ellrank` (lower = upper bound from 2-descent); integral points from Sage `integral_points` with that basis. Saturation: a prime dividing the index of the basis must satisfy $p\le 1.132,\ 1.379,\ 5.336,\ 13.894$ respectively (Hermite bound from a rigorous lower bound for canonical heights); PARI `ellsaturation` up to those bounds returns the basis unchanged, so index 1 (working log). A second basis and model for $E_{4,6}$, and PARI `hyperellratpoints` on the eight descent quartics, give the same $S$-values (working log). Mapping back (own code, `checks/thm1_mapback.py`): each integral point is converted to $(n,m)$ using the parities, divisibility ($S=2u^2$ or $6u^2$ with $u$ odd, $8u\mid Y$ resp. $72u\mid Y$, $W$ odd, $n\equiv2\ (3)$ or not according to the cell) and tested by exact lcm. The survivors are $(0,1),(1,2),(4,13),(153,1363)$ for $k=3$ and $(0,2),(3,19),(8,43)$ for $k=4$; the overlapping ones $(0,1),(1,2),(0,2)$ are excluded by $m\ge n+k$. The data points are: $(4,13)\leftrightarrow(y,Y)=(6,14)$ on $E_{3,\rm ev}$; $(153,1363)\leftrightarrow(X,Y)=(310,5458)$; $(3,19)\leftrightarrow(S,Y)=(242,3608)$; $(8,43)\leftrightarrow(S,Y)=(2646,134568)$.

*Calibration.* The pipeline reproduces the direct search ($n<4\cdot10^5$, any $m$, via $4M+1$ square), which finds exactly the same seven pairs; removing the point $S=242$ loses $(3,19)$ (the control can fail). d7 re-derived all of this with its own exact-arithmetic code and a box search $|{\rm coeff}|\le 20$ (working log: box points equal the LMFDB lists exactly). A third system (Wolfram Language) reproduces the integral $x$-values of $E_{4,2}$ and $E_{4,6}$ up to $10^5$, the five identities of Table 1 that involve $l=2$ and $k\le4$ or the value 420, and the direct search for $n\le2\cdot10^5$.

**What this does and does not prove.** Completeness rests on PARI's `ellrank` and Sage's `integral_points` (elliptic logarithms plus LLL), plus the by-hand saturation bound. We did not re-derive the Baker-type bound. A partial elementary cross-check (`e10/RESULT.md`) reproduces the $E_{4,6}$ list by descent to Pell orbits, with $d=1,2,3,11,66$ eliminated rigorously and the orbits $d=6,22,33$ only searched to $|j|\le3000$ (saved output of `e10/e10.py c6 3000`; here only `e10.py c2 300` was rerun, recovering all 13 values with none missing or extra). **Reproduce:** `python checks/ranks.py` (ranks), `checks/integral_points.py` (points), `checks/saturation.py`, `checks/second_model.py`, `checks/thm1_mapback.py`.

## 4. Theorem 2: no coincidence when the later block is longer

**Theorem 2 (candidate).** If $2\le k<l\le12$, $0\le n$, $m\ge n+k$, then $M(n,k)\ne M(m,l)$. Moreover, **[H]** if $l\ge k!$ then $M(n,k)\ne M(m,l)$ for *all* $0\le n<m$ (this corollary is an addition made while writing this note; it is not stated in `d5`, and is a variant of the remark in `b6` that $m^{l-k}<(l-1)!$; candidate).

*Proof.* Suppose $0\le n<m$ and $M(n,k)=M(m,l)=T$.

1. By Lemma 1, $P_l(m)=c\,T$ with $c=c_l(m)\mid(l-1)!$.
2. $T=M(n,k)\le P_k(n)<P_k(m)$.
3. Hence $Q(m):=\prod_{i=k+1}^{l}(m+i)=P_l(m)/P_k(m)<c_l(m)\le(l-1)!$. $\quad(*)$

Since $Q$ is increasing, $Q(m)\ge Q(0)=l!/k!$, which is $\ge(l-1)!$ when $l\ge k!$. This contradicts $(*)$ and proves the second assertion (e.g. $k=2$: every $l\ge3$; $k=3$: every $l\ge 6$). For the finitely many remaining pairs $(k,l)$ with $l\le12$, $(*)$ leaves an explicit finite set $\mathcal C_{k,l}=\{m: Q(m)<c_l(m \bmod\Lambda_l)\}$ (table of $c_l$ built exactly). For each $m\ge k$ in $\mathcal C_{k,l}$ and each defect value $c$ of block length $k$ with $cT\le P_k(m-1)$ we solve $P_k(n)=cT$ by integer bisection and test $M(n,k)=T$ exactly. $\square$ (the computation is **[EX]**)

*Result* (own code `checks/thm2_enum.py`, 22 s; agrees pair by pair with `d5/shorter_first_B12.txt`): of the 55 pairs, 34 have $\mathcal C_{k,l}=\emptyset$; the others have 4, 26, 2, 136, 15, 700, 6, 46, 4095, 16, 114, 23994, 5, 30, 287, 168346, 2, 13, 69, 781, 1133391 candidates (largest: $(k,l)=(11,12)$, $m\le 39\,916\,787$); total $1\,332\,078$ candidate $m$ (counting $m<k$, which cannot occur); zero solutions with $m\ge n+k$.

*Calibration.* Dropping the hypothesis $m\ge n+k$ (only $n<m$ is used in $(*)$), the same pipeline finds exactly 19 overlapping solutions, all with $m\le44$, e.g. $M(6,7)=M(7,8)=360360$, and these equal an independent brute-force dictionary search over all $m<30000$, so the test is not vacuous. The same dictionary recovers the seven known disjoint coincidences in the other order. Deleting the top defect class lowers the $(11,12)$ candidate count from $1\,133\,391$ to $960\,593$ (the control can fail). A brute-force check ($n<m<3000$) finds no coincidence for the 90 pairs $(k,l)$, $k\le4$, $l\ge k!$, $l\le40$ (working log).

*Formal and extended results.* A Lean 4 / Mathlib proof of the statement for $1\le k<l\le6$ was produced in `Erdos677Unequal.lean` (axioms only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`). It was recompiled independently during review, and its pasted definition of `Finset.lcmInterval` was compared with the one in google-deepmind/formal-conjectures and is identical. It uses the cruder bound $P_l(m)\mid M(m,l)\prod_{j<l}j!$ in place of Lemma 1(a), which is why it stops at $l=6$; the same file contains `decide` proofs of the four coincidences of Theorem 1 and of the $420$ copies. `d5/RESULT.md` also reports the pairs with $13\le l\le16$ except four (*saved*, not rerun here). Not covered: $l\ge13$ in general, and no uniform statement over all $(k,l)$.

## 5. Proposition 3: the regime $n<k$

**Proposition 3 (candidate, [H] + [EX]).** The solutions of $M(n,k)=M(m,l)$ with $0\le n<k\le210$, $l\ge2$, $m\ge n+k$ (all $m$ and $l$) are exactly $(n,k;m,l)=(3,4;19,2),(2,5;19,2),(1,6;19,2),(0,7;19,2)$.

*Proof.* By Lemma 3, $M(n,k)=\Lambda_N$, $N=n+k\le419$. $\Lambda_N$ changes only at prime powers, and a solution for a composite non-prime-power $N$ would be a solution for the largest prime power $N'\le N$ with the stricter condition $m\ge N$, so it suffices to treat prime powers $N\le 419$ and all $m\ge N$, $l\ge2$. For $T=\Lambda_N$: $l$ is bounded by $\Lambda_l\mid T$ and $P_l(m)/(l-1)!\le T$ ($m\ge N$); for $l\le24$ solve $P_l(m)=cT$ over the exact defect set; for $l>24$ scan the divisors of $T$ above $N$ for runs of $\ge25$ consecutive divisors and test sub-blocks exactly. $\square$

Rerun here: all prime powers $N\le419$ (working log, 115 s for $141\le N\le420$): the only nonempty case is $N=7$, $(m,l)=(19,2)$. Calibration: the known targets $210,420,1980,1861860$ are recovered; the padded copies appear for $m\ge0$; dropping the single cell $(l=3,c=2)$ loses $M(153,3)$; an independent per-$(n,k)$ solve for $k\le40$ gives the same four. For $l\in\{2,3\}$ all prime powers $N\le30000$ and for $l\le16$ all $N\le2500$ give only $N=7$ (working log, `d4_lsmall_2500.log`); equivalently $4\Lambda_N+1$ is a square only for $N=2,3,4,7$.

## 6. Observations (not theorems)

**6.1 Search ranges [EX unless stated; items marked *saved* were not rerun here and are quoted from the source folder].** (a) `b6` (*saved* for $m\le10^7$): all coincidences with $2\le l\le6$, $l<k\le100$, $m\le10^7$, every $n$: only the seven of Table 1. The range of $k$ is exhaustive because $\Lambda_{101}\approx7.04\cdot10^{42}>(10^7+6)^6$. Reduced rerun here ($m\le2\cdot10^4$, $k\le60$): the same seven. (b) `c12` (*saved*): $2\le l<k\le8$, $m\le10^8$, same seven (float prefilter with tolerance $10^{-5}$, hits verified exactly; the prefilter is heuristic). (c) `b6/l2wide` (*saved*): $l=2$, $k=3..9$, $n<10^6$, $m$ unbounded. (d) `d3` (full ranges *saved*): $l=2$, every $n$ below $N_k$ with $m$ unbounded, $k=5..12$, $N_k\approx 1.2\cdot10^8,\,8.7\cdot10^7,\,9.2\cdot10^7,\,7.6\cdot10^7,\,7.5\cdot10^7,\,6.3\cdot10^7,\,5.4\cdot10^7,\,4.4\cdot10^7$ (saved output): no solution with $n\ge k$; the only hits are the padded $420$ copies. A rerun for $k=5$ (60 s, working log) covered $n<2.02\cdot10^8$ with no hit $n\ge k$. `d3` also shows that for $l=2$ no cell is excluded by congruences (for each $k$ and defect $c$ the equation is solvable mod every $p^j$), tested on 720000 cases, with a heuristic expected count $\approx\sum_n n^{-k/2}$-type decay [EM]. (e) For $l\ge k$: `b6/lge.py` ($x<3000$, $L\le60$; *saved*) and `d5/dictsearch.py` ($m<10^6$, all $2\le k,l\le12$; *saved*; it also finds exactly the seven coincidences with $l<k$): none for $l\ge k$. All of these are finite ranges and are not proofs.

**6.2 One-sided divisibility and polynomial families (`e8`).** Write $l^*(k)$ for the least $l$ such that no window $M(m,l)$ with $m\ge n+k$, $m+l\le10^7$ divides $M(n,k)$ (for the $n$ in range). Event counts are numbers of windows for $l=2,3,\dots,l^*-1$.

| $k$ | $n$ range | $l^*$ | slack $k-l^*$ | event counts ($l=2,\dots,l^*-1$) | $l=l^*$ exhaustive in $m$ (no $m$ cutoff) for | status |
|---|---|---|---|---|---|---|
| 3 | $\le10^5$ | 3 | 0 | 476 | all $n$ | rerun, identical |
| 4 | $\le10^5$ | 4 | 0 | 7507, 3 | all $n$ | rerun, identical |
| 5 | $\le10^5$ | 4 | 1 | 28434, 27 | all $n$ | rerun, identical |
| 6 | $\le10^5$ | 5 | 1 | 85860, 151, 3 | all $n$ | rerun, identical |
| 7 | $\le10^5$ | 5 | 2 | 218099, 517, 10 | $n<90576$ | counts rerun; exhaustive range *saved* |
| 8 | $\le3\cdot10^4$ | 5 | 3 | 250068, 4850, 29 | $n<25860$ | *saved* |
| 9 | $\le3\cdot10^4$ | 6 | 3 | 445303, 9879, 75, 2 | all $n$ | *saved* |
| 10 | $\le3\cdot10^4$ | 6 | 4 | 734726, 16090, 160, 5 | $n<20316$ | *saved* |
| 11 | $\le3\cdot10^4$ | 6 | 5 | 1163019, 24217, 307, 17 | $n<8268$ | *saved* |
| 12 | $\le3\cdot10^4$ | 7 | 5 | 1716203, 34634, 554, 42, 2 | $n<15786$ | *saved* |

For all of $k=3..12$ at $n\le2000$ the counts were rerun and match the saved output. The values $l^*$ are in-range empirical values; late sporadic events ($k=4$, $l=3$: $n=283$, then $n=55383$) show that the absence of late events is no evidence of termination, and $l=4$ events at $k\ge8$ keep appearing up to the edge of the range. Two families (candidate): $(n+1)(n+4)/2$ and $(n+2)(n+3)/2$ are consecutive integers (the numerators differ by 2), so $M(m,2)\mid M(n,k)$ for $k\ge4$ along $m\approx n^2/2$ whenever the two factors divide $M(n,k)$ (exactly for $n\not\equiv 2\pmod 3$ at $k=4$; checked $n\le20000$, the only disagreements are $n\in\{0,1\}$); and $(n+1)(n+8),(n+2)(n+7),(n+4)(n+5)$ differ successively by 6, so when all three are divisible by 6 their sixths are three consecutive integers, giving $M(m,3)\mid M(n,k)$ for $k\ge8$ (exact conditions $n\not\equiv 0\ (3)$, $\not\equiv6\ (7)$, $\not\equiv3\ (5)$; disagreements only for $n\le5$). The $e8$ size inequalities (the $l<k$ analogue of the capacity bound) get weaker, not stronger, with the slack $k-l^*$: no route to a contradiction.

**6.3 The elementary half of $(4,2)$ and why the other half resists (`d2`).** With $t=n^2+5n+5$: for $c=2$, $W^2-2t^2=-1$ (Pell orbit $M_2^j(1,1)$, $M_2=\begin{pmatrix}3&4\\2&3\end{pmatrix}$); for $c=6$, $3W^2-2t^2=1$. Together with $4t+5=(2n+5)^2$ and the cell condition, a residue sieve over primes $53,73,97,107,193,1153$ leaves $j\equiv1,2,861,862\pmod{864}$ for $c=2$, and a Jacobi-symbol argument ($M^{2q}\equiv-I\pmod{A_q}$) removes everything but $j=1,2$ (that is $(n,m)=(0,2),(3,19)$). This proves the cell $n\not\equiv2\pmod 3$ elementarily (candidate; the periodicity of the Jacobi symbol was machine-checked, not proved). For $c=6$ the sieve leaves $j\equiv0,2,3024\pmod{6048}$; $j=2$ gives $(8,43)$, but $j\equiv0\pmod{3024}$ ($j\ge3024$) survives every modular test because the degenerate $j=0$ ($t=1$, $n=-1$) is itself a solution lying in the cell. No $j\le40000$ in the class is a solution ($t\sim10^{39800}$). A proof of this class needs a non-modular input, which is what the elliptic-curve computation of section 3 supplies. Rerun: all counts in working log end with zero failures.

## 7. Prior work and attribution

What we read, and what was not read, is stated honestly; where only an abstract or a citation was seen, details are marked.

* **$(3,2)$, $n$ even.** Mordell, *On the integer solutions of the equation $y(y+1)=x(x+1)(x+2)$*, Pacific J. Math. 13 (1963) 1347–1351 (text read by `d1`): solves it completely; our $E_{3,\rm ev}$ list is his. This part is not new.
* **Neighbouring equations of the same family.** MacLeod–Barrodale, Canad. Math. Bull. 13 (1970) 255–259 (read in full by `f2`; equal-product case); Hajdu–Pintér, Publ. Math. Debrecen 56 (2000) 391–403 and Kovács, Publ. Math. Debrecen 72 (2008) 243–255 (read in full by `f2`), tabulating $P_k=cP_l$ and binomial variants for $c=1,\tfrac12,3,6$; Boyd–Kisilevsky, Pacific J. Math. 40 (1972) 23–32 (search summary only); Cohn (1971), Jeyaratnam (1975), Akbik (2002) for four-versus-four with factor 2 (abstract level). For $(3,2)$ with other multipliers: Avanesov ($3y(y+1)=x(x+1)(x+2)$), Tzanakis–de Weger (1989) and Mohanty, *Acta Math. Hungar.* (1991) ($y(y+1)=2x(x+1)(x+2)$; note the factor 2 is on the other side from ours, and the curve has conductor 916, not 88), Hajdu–Pintér no. 13 (multiplier 6); all seen at abstract or table level only. There is a sizeable literature treating $x(x+1)(x+2)(x+3)=c\,y(y+1)(y+2)(y+3)$ one constant at a time by Pell equations, recurrence sequences and quadratic residues, starting from Cohn (1971, $c=2$) and Ponnudurai (1975, $c=3$), with later papers for $c=7/11,10,11,13,15,19,30,\dots$ in Chinese university journals (database records only were seen: e.g. Cheng–Ma for $c=11$; Zhang–Luo for $7/11$; Guo–Luo for $10$ and $13$; Yang Chun-de, *J. Sichuan Normal Univ.* 2009, for $19$; Duan–Yu, *J. Southwest Jiaotong Univ.* 2012, for $15$). The method of section 6.3 is the same as theirs. [Full bibliographic details still to be completed from the journals.] Saradha–Shorey, Proc. Indian Acad. Sci. Math. Sci. 100 (1990) 107–132 (abstract only: finiteness for block-ratio equations under assumptions).
* **Search outcome (`f2`).** The equations $x(x+1)(x+2)=2y(y+1)$ (curve of conductor 88), $x(x+1)(x+2)(x+3)=2y(y+1)$ and $=6y(y+1)$ (conductors 1088, 6336) were **not found in print** in the sources we searched; one possible overlap could not be read (Yang Yaqin, *J. Langfang Normal Univ.* 2024(3), 33–34, on $Kx(x+1)=Dy(y+1)(y+2)(y+3)$, abstract only: $(K,D)=(2,1)$ and $(6,1)$ would be our two equations; **this must be read before the $(4,2)$ case is described as new**), and Guy B35 and Erdős–Graham (1980) were not read. We therefore do not claim novelty; the equations are elementary enough to sit in a table we did not reach.
* **Periodicity of the product/lcm ratio.** Farhi, and then Hong–Yang, showed that $P/M$ for consecutive integers is periodic with period dividing $\operatorname{lcm}(1,\dots,k)$; Farhi–Kane, *New results on the least common multiple of consecutive integers*, Proc. Amer. Math. Soc. 137 (2009) 1933–1939 (doi 10.1090/S0002-9939-08-09730-X; abstract read) determined the exact smallest period. Lemma 1 is therefore known; we prove it directly only to keep the note self-contained. The elliptic-logarithm method behind `integral_points` is Stroeker–Tzanakis and Gebel–Pethő–Zimmer; for general cubics, Stroeker–de Weger, Acta Arith. 87 (1999) 339–365.
* **Equal-length problem.** Lengths 1 and 2 elementary; length 3: Chan (arXiv 2408.01306; published 2025, doi 10.1007/s10998-025-00635-3) and Danesh–Bianchetti (IJMTT 72(9), 2026, doi 10.14445/22315373/IJMTT-V72I9P101); length 4: Ponnudurai, J. London Math. Soc. (2) 10 (1975) 232–240 (applied by Danesh–Bianchetti); lengths 5 and 6: 2026 manuscripts by k4its1t (repository `erdos-677-length-five`, commit f9c2cf5, genus-two branches and abelian logarithms) and MaxwellLaw (`erdos-677-research`, `docs/K6_THEOREM.md`; four elliptic curves), recorded in a working literature map as complete-proof claims not independently replayed by us; also the preprint *Equal least common multiples of blocks of six consecutive integers* (alphaXiv, 26 Nov 2026, AI-assisted, review pending; read in full during review) and the public account it credits, P. White with Claude, *Erdős Problem a Day*, entry 677 (July 2026); length 7 and above open. Machine-checked proofs of lengths 2–4 already exist (e.g. Cameron-Lyons, `formal-math-lab`, Nov 2026; see `c18/RESULT.md`), so nothing here should be presented as a first formalisation of those. Our results do not use these papers.
* **Forum.** The erdosproblems.com forum thread for problem 677 (comment of 2 Apr 2026, display name not recorded here) lists $(8,4;43,2)$, $(153,3;1363,2)$ and the padded $420$ copies without proof; it is the earliest public record we found for them. Formal-conjectures PR #8441 (opened 27 Nov 2026) repeats the first two.

## 8. The equal-length conjecture is untouched

Nothing above bears on $M(n,k)\ne M(m,k)$, $m\ge n+k$. Theorem 2 concerns $l>k$ and is proved by a size argument that has no analogue at $l=k$ (the defect inequality $(*)$ degenerates to $1<c_l(m)$). The searches 6.1 (e) report no coincidence with $l\ge k$ in their ranges, which is a data point only.

## 9. What is not proved

1. Completeness of the integral-point lists in Theorem 1 relies on library implementations (PARI, Sage) and a hand-checked saturation bound; it has not been verified by a second independent *method* over the full range (the Pell-orbit sieve of $e10$ is partial; the second model/basis and the Wolfram check use the same theory or a bounded range).
2. Theorem 2 is proved only for $l\le12$ (plus the $l\ge k!$ family); $k<l$ with $l\ge13$ is open here. Lean covers only $l\le6$, and uses a weaker bound than $(l-1)!$.
3. Nothing is shown for $l\ge3$, $l<k$ beyond the finite searches of 6.1; no bound on the *number* of solutions of $M(n,k)=M(m,l)$ is known to us; the searches suggest the seven solutions of Table 1 are the only ones with $l\ge2$ but that is empirical.
4. Proposition 3 is a finite range ($k\le210$ all $l$; $l\le16$ to $N\le2500$; $l\le3$ to $N\le30000$).
5. The elementary proof of the $c=2$ half of $(4,2)$ is a machine-checked chain with a Jacobi-symbol periodicity argument that is not proved symbolically; the $c=6$ half is not obtained elementarily.
6. Literature coverage is by topic and author search only; the points marked "to be added" and the unread sources in section 7 must be resolved before any statement of novelty.

## 10. Reproduction and provenance of numbers

Requirements for `checks/`: Python 3.11 with `cypari2` (PARI 2.15.4 was used) and the pip-packaged Sage components `passagemath-schemes`, `passagemath-eclib`, `passagemath-symbolics` (version 10.8.15 was used); the last three scripts below need only the standard library.

| script | what it does |
|---|---|
| `checks/ranks.py` | PARI `ellrank` and saturation at primes $\le100$ for the four curves |
| `checks/integral_points.py` | Sage `integral_points` from that basis |
| `checks/saturation.py` | height lower bound, Hermite index bound, saturation up to the bound (index 1) |
| `checks/second_model.py` | second model and basis for $E_{4,6}$; point search on the eight descent quartics |
| `checks/thm1_mapback.py` | maps integral points back to $(n,m)$, exact lcm test, identities, cell rule, controls |
| `checks/thm2_enum.py 12 30000` | Theorem 2: candidate sets and exact check for all $2\le k<l\le12$, with calibration |
| `checks/cor_l_ge_kfact.py 3000` | brute-force check of the $l\ge k!$ corollary |
| `checks/pell_chain.py` (uses `checks/common.py`) | the residue/Jacobi chain of section 6.3; writes its tables to the current directory |

Lean: `Erdos677Unequal.lean` compiles against Mathlib alone (about a minute); it ends with `#print axioms` for every theorem. The definition of `Finset.lcmInterval` at its top is copied verbatim from google-deepmind/formal-conjectures (`FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean`).

Numbers in sections 3–5 were recomputed with these scripts before publication. Numbers in section 6 marked *saved* come from the working folders and are not reproducible from this repository. One inconsistency between working files is recorded: a working summary said 35 of the 55 candidate sets in Theorem 2 are empty; the count is 34.
