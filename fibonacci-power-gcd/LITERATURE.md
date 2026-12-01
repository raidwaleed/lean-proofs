# Literature report: gcd of all sums of k consecutive Fibonacci / Lucas cubes

Compiled 1 December 2026. Every source below was opened and read in full text unless stated
otherwise. Quotations of formulas are transcribed from the PDFs, whose text was extracted
locally.

## Notation used here

For a sequence X and k ≥ 1, let G³_X(k) be the gcd over all starting points n of
X_n³ + ⋯ + X_{n+k-1}³. Likewise G_X(k) is the gcd without cubes, which Guyer and Mbirika write
F(k) and L(k).

**Indexing.** The sources start windows at n ≥ 1 (Guyer–Mbirika, Mbirika–Spilker) or use
X_{n+1}, …, X_{n+k} with n ≥ 0 (He). We use windows X_n, …, X_{n+k-1} with n ≥ 0. All three
conventions give the same gcd. The window sums obey a linear recurrence with constant term ±1:
order 2 for plain sums, order 4 for cubes (He, Theorem 1). So any run of consecutive windows
generates the same ideal as all windows, including windows that start earlier.

## 1. Guyer and Mbirika (2021): plain sums

D. Guyer, A. Mbirika, *GCD of sums of k consecutive Fibonacci, Lucas, and generalized
Fibonacci numbers*, J. Integer Seq. 24 (2021), Article 21.9.8.
https://cs.uwaterloo.ca/journals/JIS/VOL24/Mbirika/mb5.html ; arXiv:2104.12262 (v2, read).

- Theorem 3.1, Corollaries 3.2 and 3.3: F(k) = gcd(F_{k+1} − 1, F_{k+2} − 1) and
  L(k) = gcd(L_{k+1} − 1, L_{k+2} − 3).
- Table 1, from Theorems 4.7, 4.8, 5.5 and 5.6, gives the closed forms:

| k | F(k) | L(k) |
|---|---|---|
| k ≡ 0, 4, 8 (mod 12) | F_{k/2} | 5·F_{k/2} |
| k ≡ 2, 6, 10 (mod 12) | L_{k/2} | L_{k/2} |
| k ≡ 3, 9 (mod 12) | 2 | 2 |
| k ≡ 1, 5, 7, 11 (mod 12) | 1 | 1 |

- Question 7.5 asks for the squares.
- OEIS A210209 ("GCD of all sums of n consecutive Fibonacci numbers") and A229339 (the same
  for Lucas numbers) are these sequences; both were found by searching the OEIS for their
  first terms.

## 2. Mbirika and Spilker (2022): squares, and Question 6.1

A. Mbirika, J. Spilker, *GCD of sums of k consecutive squares of generalized Fibonacci
numbers*, Fibonacci Quart. 60(5) (2022), 255–269.
https://www.fq.math.ca/Papers1/60-5/mbirika.pdf (read); arXiv:2204.12626 v2 (13 Jan 2023,
read). Section 6 has the same wording in both versions.

The paper proves G²(k) = gcd(G_kG_{k+1} − G_0G_1, G²_{k+1} − G²_1, G²_{k+2} − G²_2) and gives
closed forms in the Fibonacci and Lucas cases.

**Question 6.1** is in Section 6.1, "Extension to higher powers", journal pp. 267–268 (arXiv v2
p. 13). The prose is summarised below; the formulas are transcribed exactly. Read the PDF for
the original wording.

- **Context.** For even k, the paper recalls G(k) = gcd(G_{k+1} − G_1, G_{k+2} − G_2)
  (Guyer–Mbirika, Theorem 15) and G²(k) = gcd(G²_{k+1} − G²_1, G²_{k+2} − G²_2) (its own
  Theorem 3.11).
- **First guess.** It suggests that Gⁿ(k) = gcd(Gⁿ_{k+1} − Gⁿ_1, Gⁿ_{k+2} − Gⁿ_2) might hold
  for some even k and n ≥ 3, but remarks that this does not seem true even for n = 3.
- **Conjectures for n = 3 and even k**, from Mathematica data (formulas exactly as printed):

      F³(k) = gcd(F³_{k+1} − 1, F³_{k+2} − 1)        if 6 divides k,
      F³(k) = ½ · gcd(F³_{k+1} − 1, F³_{k+2} − 1)    if 6 does not divide k;

      L³(k) = gcd(L³_{k+1} − 1, L³_{k+2} − 9)        if 6 divides k,
      L³(k) = ½ · gcd(L³_{k+1} − 1, L³_{k+2} − 9)    if 6 does not divide k.

- **The question itself** asks whether this conjecture can be proved, and extended to n ≥ 4.

The arXiv v2 text of Section 6.1 has the same formulas, including the "− 9", as the journal.

The question therefore has three parts:

- (a) prove the two cube formulas for even k;
- (b) extend them to n ≥ 4;
- (c) implicitly, find the right formula, since the general n-th power guess already fails at
  n = 3.

### Our own computer check of the printed formulas

Script: `conj_check.py`; output: `conj_check.out`; even k ≤ 1000; exact integer arithmetic.
Write D_F(k) = gcd(F³_{k+1} − 1, F³_{k+2} − 1).

| Variant tested | Result |
|---|---|
| Fibonacci, as printed | fails for all 500 even k |
| Lucas, as printed (−9) | fails for 499 of 500 even k |
| Fibonacci, two case conditions interchanged | holds for all 500 even k |
| Lucas, cases interchanged, −9 kept | fails for 499 of 500 |
| Lucas, printed cases, −27 = L_2³ in place of −9 | fails for 500 of 500 |
| Lucas, cases interchanged, −27 | fails for 103 of 500 |

- **Why the printed Fibonacci form fails.** When 6 ∤ k, D_F(k) is odd, so ½·D_F(k) is not an
  integer (He's parity remark, below). When 6 | k, the true value is ½·D_F(k), not D_F(k).
- **The interchanged Fibonacci form** looks like a typo in the case labels. Our Corollary 3 in
  PROOF.md proves it for all even k.
- **Lucas.** The last variant fails at k = 6 (true value 2, the gcd gives 28), k = 22 (199 vs
  1393 = 7·199) and k = 24 (1080 vs 28080). We tested only these four Lucas variants. We do not
  claim that no other repair of the printed shape could work.

## 3. The reported refutation ("27 Nov 2026")

A lead we were given mentioned a computational refutation dated 27 November 2026 by "another group". **We
could not confirm a source with that date or attribution.** The closest match is:

Zixuan He (University of Glasgow), *Finite observable modules for recurrence-window
divisibility*, Zenodo preprint, version 1.0, published 30 November 2026, CC BY 4.0,
DOI 10.5281/zenodo.24669514, https://zenodo.org/records/24669514. The PDF is 7 pages; the full
text was read. It is not peer reviewed.

- **Theorem 1.** For any Gibonacci sequence, the cube windows satisfy
  W(n+4) = 3W(n+3) + 6W(n+2) − 3W(n+1) − W(n), with characteristic polynomial
  (x² − 4x − 1)(x² + x − 1). Hence the gcd over all windows equals the gcd of the first four.
- **Section 4.** The half-gcd branches cannot hold when 6 ∤ k, since D_F(k) and D_L(k) are
  then odd. Propositions 2 and 3 give the counterexamples H_F(2) = 1, H_F(6) = 2 ≠ D_F(6) = 4,
  H_L(2) = 1 and H_L(12) = 20 ≠ D_L(12) = 2. The Lucas check keeps the printed −9.
  - We re-derived these values; they are correct.
- **Section 7** remarks that the natural second difference is L³_{k+2} − 27, not −9.
  (He's abstract states that the counterexamples refute both even-length branches of each
  printed formula.)
- **No general formula** for the cube gcd is given or conjectured. The rest of the preprint is
  about a different question (Gryszka's seed count).

We credit He for the four-window reduction and for the refutation of the printed formulas.

- Our proof of the main theorem does not use the four-window reduction; it works modulo prime
  powers directly.
- We use He's recurrence only to note that windows starting at n ≥ 0 and at n ≥ 1 give the same
  gcd. That remark is not formalised.

## 4. Other searches

- **the-omega-institute/trureturing** (GitHub; a group that formalises open problems in Lean).
  - PR #23040 (closed 28 Oct 2026) proves Mbirika–Spilker **Question 6.2**: scaling of the
    power-window gcd by the seed gcd, for every n ≥ 3.
  - Its problem file `Problems/mbirika-spilker-gibonacci-power-gcd-normalization.md` states
    that the result gives no closed formula for the coprime-seed gcd and does not settle
    Question 6.1. It lists Question 6.1 as still open in that repository.
  - Searches of that repository for "Mbirika", "Question 6.1", "Fibonacci cubes", "cube window
    gcd" and "Gibonacci cube" (1 Dec 2026) found nothing later on Question 6.1.
  - Their other Mbirika items (Fiebig–Mbirika–Spilker questions; Mbirika–Schrader–Spilker
    Conjecture 32) concern different problems.
- **Mbirika, Schrader, Spilker**, *Pell and associated Pell braid sequences as GCDs of sums of
  k consecutive Pell, balancing, and related numbers*, J. Integer Seq. 26 (2023), Article
  23.6.4; arXiv:2301.05758 (read).
  - It defines S^m(k) for m-th powers of six Pell-type sequences.
  - It has results for m = 1 and partial results and questions for m = 2 (Partial Result 29,
    Question 30, Question 31, Conjecture 32).
  - Nothing about Fibonacci or Lucas cubes.
- **arXiv author listing** (API, 1 Dec 2026). Mbirika's arXiv papers since 2021 are 2104.12262,
  2111.13276, 2201.08490, 2204.12626, 2301.05758, 2408.14632 and 2511.10797.
  - 2408.14632 (Fiebig–Mbirika–Spilker, Lucas-sequence periods) was opened: no cubes, no
    window-gcd of powers.
  - 2511.10797 (weighted sums of Lucas sequences, Nov 2025) was opened. Its "Question 6.1" is
    a different question (closed forms for Σ U_i^r). No cube gcd appears.
  - Searching arXiv for "Spilker" returns only unrelated astronomy authors beyond the papers
    above.
- **Semantic Scholar** lists one citing paper of arXiv:2204.12626, the Pell paper above. That
  list may be incomplete.
- **OEIS** (1 Dec 2026): searches for 1,1,2,1,1,2,1,9,2,11,1,4,1,29,2,63 and for the
  subsequences 9,2,11,1,4,1,29,2,63 and 29,2,63,1,38,1,55,2,199 (Fibonacci cubes), and for
  1,1,2,5,1,2,1,45,2,11,1,20,1,29,2,315 and 45,2,11,1,20,1,29,2,315 (Lucas cubes), return no
  results. Control queries for the plain sequences return A210209 and A229339, so the search
  works.
- **Web searches** (arXiv, Fibonacci Quarterly, INTEGERS, J. Integer Seq., MathOverflow,
  general web) for "gcd" with "sums of consecutive Fibonacci cubes", "Lucas cubes" and
  "Gibonacci higher powers" found nothing beyond the items above.

### What we could not check

- Paywalled indexes: MathSciNet, zbMATH full text, Google Scholar "cited by".
- Spilker's 2016 chapter, which the omega-institute notes also did not inspect.
- Anything posted after 1 December 2026.


### Second search pass (1 December 2026, evening)

Nothing found contains a formula for the gcd
of sums of k consecutive Fibonacci or Lucas cubes.

- **Works citing the two source papers.**
  - OpenAlex lists one paper citing Mbirika–Spilker: the Pell paper, already read.
  - It lists four papers citing Guyer–Mbirika: Mbirika–Spilker, the Pell paper, a 2026 paper on
    cordial graphs and k-Pisano–Legendre primes, and arXiv:2511.21175 on group pseudocentres.
    None of these, judging by title, is about power sums.
  - Crossref records 0 citations of the Fibonacci Quarterly DOI.
- **zbMATH Open** ("Mbirika Spilker", "consecutive cubes Fibonacci gcd", "sums of consecutive
  Fibonacci cubes"). The only hits are the Pell paper, a withdrawn note on cyclic numbers, and
  arXiv:2611.32519 below.
- **arXiv:2611.32519** (Mandal and Mohan, *Integral means of Fibonacci numbers*, 24 Nov 2026) was
  opened. It studies when the length n divides the first n terms of sums of Fibonacci
  numbers, squares and cubes (arithmetic means). That is a different question: there is no gcd
  over all windows, and it does not cite Mbirika–Spilker.
- **arXiv:2611.21142** (Cassini ovals, 16 Nov 2026) and **arXiv:2510.02008** concern a different
  conjecture of Gullerud–Johnson–Mbirika on tridiagonal matrices.
- **arXiv searches** for abstracts with "consecutive" + "Fibonacci" + "cubes" (22 hits, all
  about Fibonacci-cube graphs or the paper above), for "Mbirika" in abstracts, and for
  "Question 6.1" + Fibonacci: nothing relevant.
- **Zenodo searches:** the only relevant record is He's preprint. *Sums of cubes over odd-index
  Fibonacci numbers* (Frontczak, INTEGERS 18 (2018) #A36) gives closed-form sums, not gcds.
- **GitHub issue and PR search** ("Mbirika Spilker cube", "Question 6.1 Mbirika"): only the
  omega-institute items listed above, none on Question 6.1.

**Still not checked:** MathSciNet, the zbMATH reviews that the open interface withholds,
Google Scholar "cited by", and anything posted after this date.

## 5. Verdict on novelty

**To our knowledge the closed formula is new.** For every k ≥ 1:

- G³_F(k) = F(k) · 3^[8 | k] / 2^[6 | k], and
- G³_L(k) = L(k) · 3^[8 | k] / 2^[6 | k],

where F(k), L(k) are the Guyer–Mbirika gcds above. Equivalently,
G³_F(k) = g·3^[3 | g]/2^[4 | g] with g = F(k), and the same with g = L(k).

Evidence:

- No source found states it.
- The only published or posted work on Question 6.1 (He, 30 Nov 2026) refutes the printed
  formulas and gives no replacement.
- The omega-institute records list Question 6.1 as unresolved as of 28 Oct 2026.

What it answers:

- **Fibonacci, part (a):** it proves the printed conjecture *after the two case conditions are
  interchanged* (Corollary 3 in PROOF.md). A referee may regard the Fibonacci statement as
  essentially conjectured by Mbirika and Spilker up to that typo. The novelty there is the
  proof.
- **Lucas, part (a):** the printed shape is wrong, and the four variants we tested (cases
  interchanged, and/or −27 in place of −9) also fail. Our formula replaces it, and is new as far
  as we can tell.
- **Odd k:** not covered by the question; our formula covers it.
- **Part (b), n ≥ 4:** in this section, cubes only. Update of 2 Dec 2026: n = 4 is now proved (§6 and `powers/`); n ≥ 5 is still open.

Our proof does not use He's four-window theorem, but we acknowledge it as prior work on the
same object.

## 6. Higher powers (p ≥ 4), checked 2 December 2026

- **OEIS:** no hits for the Fibonacci and Lucas sequences at p = 4, 5, 6 and 8 (first 12–18
  terms of each).
- **arXiv API:** four queries returned no papers:
  - `all:"fourth powers" AND all:Fibonacci AND all:gcd`;
  - `abs:"consecutive" AND abs:"Fibonacci" AND abs:"fourth powers"`;
  - `abs:"Lucas numbers" AND abs:"fourth powers"`;
  - `abs:"sums of powers" AND abs:"Fibonacci" AND abs:"divisor"`.
- **Web:** two web searches found nothing on gcds of windows of fourth powers.
- **Sum identity:** closed forms for sums of fourth powers are classical. For example, Adegoke,
  *Sums of fourth powers of Fibonacci and Lucas numbers*, arXiv:1706.00407, generalises
  Melham. Only the abstract-level formula was seen, not the full paper. Our first-window identity
  is an equivalent re-derivation, not new.
- **Sources:** none of the sources in §§1–4 treats p ≥ 4 beyond Mbirika–Spilker's question.
  The Pell-type paper defines m-th powers for Pell sequences only.
- **Conclusion:** to our knowledge, the p = 4 formulas gcd(6k, F_k) (Lucas) and
  gcd(6k, F_k)/gcd(5, k) (Fibonacci) are new, both as statements and as proofs.

## 6. Citation-index check (added 2 December 2026)

Run separately from the searches above.

- **Google Scholar** (searched in a browser, 1 Dec 2026 about 16:40 UTC).
  - Guyer–Mbirika (2021) shows "Cited by 7". The seven citing items are: the two versions of
    Mbirika–Spilker (2022); Mbirika–Schrader–Spilker (2023, Pell); Bastasz, *Pisano Periods with
    Unique Moduli* (Fibonacci Quart. 2025); Andoyo, *(a, b)-Fibonacci–Legendre Cordial Graphs and
    k-Pisano–Legendre Primes* (arXiv:2601.10561); Hawarey, *GCD-Augmented Fibonacci Sequences*
    (2026); Brescia et al., *The Pseudocentre of a Group* (2025). None concerns sums of cubes or
    higher powers. Only titles and snippets were read for the last four.
  - Mbirika–Spilker (2022), both versions, shows no "Cited by" link.
  - Phrase searches since 2021 for "consecutive Fibonacci cubes", "cubes of consecutive
    Fibonacci", "consecutive cubes of Fibonacci" with gcd, and for Mbirika with cubes / third
    powers / fourth powers, returned no articles. A search for "Question 6.1" with Mbirika and
    Spilker returned only the source paper. He's Zenodo preprint is not indexed.
- **Semantic Scholar API**: arXiv:2104.12262 has 5 citing papers (a subset of the Google Scholar
  seven); arXiv:2204.12626 has 1 (the Pell paper); arXiv:2301.05758 has 0.
- **OpenAlex API**: same citing sets. Keyword searches returned nothing on the gcd of window sums
  of cubes or fourth powers. Nearest item: *Integral Means of Fibonacci Numbers: Divisibility,
  Density, and Arithmetic Structure* (arXiv:2611.32519, 24 Nov 2026), which studies which n
  divide sums of Fibonacci numbers, squares and cubes along arithmetic progressions; from its
  abstract this is a different question (divisibility by n, not the gcd over all windows). Its
  full text was not read.
- **Still not checked**: MathSciNet (subscription); anything unindexed or unposted.

Outcome: no prior statement or proof of the cube or fourth-power gcd formulas was found.
