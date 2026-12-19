# L, phase 8: prior-art search for the campaign's claims

Role: literature reviewer. 19 Dec 2026. Written progressively.
Rule followed: nothing here says a result is absent from the literature; each section says what was searched
and what was found. Tags: **[READ]** = I read the statement in the source (arXiv full text) this session;
**[RECORD]** = bibliographic data confirmed from a publisher / OpenAlex / zbMATH record, content not read;
**[MEMORY]** = from memory, not checked this session.

Tools used: alphaXiv full-text search and PDF reading, OpenAlex reference resolution, web search and page fetches
(Cambridge Core, combinatorics.org, emis Zentralblatt mirror, erdosproblems.com).

## 0. Things already in the literature that the papers must acknowledge (read this first)

1. **The constant 0.7045 and the conjecture f(n) ~ 0.7045 n/sqrt(log n) are published.**
   Balaji, Edwards, Loftin, Mcharo, Phillips, Rice, Tsegaye, *Lattice configurations determining few distances*,
   arXiv:1911.11688 (v3, 7 Jul 2023) **[READ]**. Section 4.3 proves that the triangular-lattice disc with n points
   has k = c' (2 sqrt3 / pi) n / sqrt(log n) (1+o(1)) distances, c' = 0.638909405 (their (1), (2)); the square-lattice
   disc has c (4/pi) n/sqrt(log n), c = 0.764223654. Their **Conjecture 4.1**: "If f(n) is the minimum number of
   distinct distances determined by n points in a plane, then f(n) = c n/sqrt(log n)(1+o(1)), where
   c = (1/pi) (2 sqrt3 prod_{p = 2 mod 3} p^2/(p^2-1))^{1/2} = 0.704498...". They also say lattice discs "or efficient
   subsets thereof" are conjecturally optimal within their lattices.
   Consequence: our Proposition "g(k) >= ... (triangular disc)" and the constants 0.7045, 0.9730 are **not new**;
   cite this paper for both, and state our subset theorem (C1) as proving, for positive-density subsets of the lattice
   disc, the within-lattice part of what they conjecture ("efficient subsets thereof" cannot beat the disc
   asymptotically).
2. **The same lower bound for g(k) appears in a withdrawn preprint.** L. Wang, *On few-distance sets in the plane*,
   arXiv:2510.09800 (v1 10 Oct 2025; **v2 withdrawn by the author: "Error in the proof, claimed asymptotic fails"**)
   **[READ v1]**. Its Theorem 7.1 states (pi/(3 C(Lambda_hex))) k sqrt(log k)(1+o(1)) <= g(k) <= C k log k and claims
   g(k) ≍ k sqrt(log k) (the claim ≍ is unjustified: upper bound is k log k). Lemma 4.4(ii) there: if X is a subset of
   a lattice window W with |W \ X| = o(R^2) then every short lattice vector is a difference of X (density-one subsets
   only). Do not cite as a source of results; mention only if a referee would expect it.
3. **Erdős–Fishburn, exact statement.** Quoted in Balaji et al. as "Conjecture 1.4 (Conjecture 1, [EF])": "There
   exists at least one k-optimal configuration in L_Delta for all k >= 3, and all k-optimal configurations are
   represented by subsets of L_Delta for all k >= 7" **[READ, secondary]**. Same wording in Bao–Yu arXiv:2509.00880
   ("For any m >= 3, at least one of the maximum m-distance sets lies within triangular lattices. If m >= 7, then
   maximum m-distance sets can only be found in triangular lattices") **[READ, secondary]** and in the Zentralblatt
   review Zbl 868.52007 (J. de Loera): "They conjecture that such maximal point set for k >= 7 must be subsets of the
   triangular lattice" **[READ, review]**. g(k) in Balaji et al.: "the maximum number g(k) of points in a plane that
   determine at most k distinct distances" (at most k; some authors use exactly k). The original paper was not read.
   Sheffer's survey (arXiv:1406.1949v3, Section 2) words it differently: "Erdős and Fishburn [24] conjectured that,
   for infinitely many values of n, there is an n-point subset of the triangular lattice that minimizes the number of
   distinct distances (not only asymptotically)" **[READ]**.
4. **Errors in the Erdős–Fishburn tables are documented**: Balaji et al. correct the distance counts for hexagonal and
   square arrays (their Table 1); Bao–Yu Remark 3.1 note that the 10-distance, 25-point set of [EF] has 11 distances
   **[READ both]**.

5. **The constant c_K for imaginary quadratic K (g = 1) is Bernays's constant in the normalisation of Moree–Osburn.**
   Moree and Osburn, *Two-dimensional lattices with few distances*, arXiv:math/0604163v2 **[READ]**: the "Erdős number"
   E_L = F_L d^{1/2} of a planar lattice (population fraction times covolume, Conway–Sloane's definition) is finite iff
   the lattice is arithmetic (their Prop. 1, from Kühnlein's criterion), E(D) is given in closed form (their (3.1),
   (3.4): for fundamental D, E(D) = (|D|/2^{omega(D)}) sqrt(L(1,chi_D)/(pi phi(|D|))) prod ...), and **Theorem 1**: the
   hexagonal lattice has the least, E(-3) = 0.5533117758; the next are E(-4) = 0.7642236536, E(-7) = 0.9587138120,
   E(-15) = 0.9719612596 (Example 5.1), and the set of lattices with E_L < r is finite and computable. Our disc constant
   is (4/pi) E: (4/pi)(0.55331) = 0.70450, (4/pi)(0.76422) = 0.97304. So for g = 1 the constant c_K, the ranking of
   quadratic fields, and "Q(sqrt-3) is the unique minimiser among lattices" are **known**; only the CM (g >= 2,
   cut-and-project) extension can be claimed, and the statement "no imaginary quadratic field other than Q(sqrt-3),
   Q(i) has constant below 1" should be checked against their table (E(-7)(4/pi) = 1.2207 > 1) and cited to them.
6. **Coordinates of rational-squared-distance sets in a quadratic field is classical for integral point sets**
   (Kemnitz 1988, "characteristic"): quoted as the "Grid Theorem" attributed to Kemnitz in Avdeev–Lushina,
   arXiv:2407.08121, Thm 2.9 **[READ, secondary]**: a planar integral point set of characteristic p can be placed on
   {(a_i/(2m), b_i sqrt(p)/(2m))}. Our "F = Q iff K imaginary quadratic" foundation is the same computation for
   distance *ratios*; say "as in the theory of integral point sets [Kemnitz; Kurz–Wassermann]".

## C1. Sharp distinct distances for positive-density subsets of a lattice disc

Searched: alphaXiv full text ("distinct distances" + subsets of the integer lattice / dense subsets / positive density;
difference sets of dense subsets of Z^2; sums of two squares in difference sets); web (extended) for the same with
"(1+o(1))", Landau–Ramanujan; Sheffer's survey arXiv:1406.1949v3 (Sections 1-4, 6-9 as returned by the reader; its
page 5 and pages 8-9 were not returned); Cilleruelo–Sharir–Sheffer.

Found (closest first):
- **Balaji et al. 1911.11688** (item 0.1): full discs only; conjecture that discs "or efficient subsets thereof" are
  optimal in the lattice. No theorem on subsets.
- **Croot, Mao, Pohoata, Sheffer, Yip**, *A combinatorial large sieve for Sidon sets, distances, and norm forms*,
  arXiv:2606.17487 (June 2026) **[READ via fetch summary; first 100k characters]**. Thm 1.5: Q primitive positive
  definite, A in [N]^2 with every value of Q on A - A taken at most B times implies |A| << sqrt(B) N exp(-c log N/loglog N);
  Thm 1.9/1.10: same for norm forms of a number field. Method: residue classes mod primes (|A_p| <= alpha p^r) and an
  entropic large sieve. This is about *multiplicities* (sets with no popular distance are sparse), not the *number* of
  distances of a dense set, and has no sharp constant; but it is the nearest published use of "residues of A mod p
  control norms of A - A", and it treats norm forms. Must be cited next to Theorem NK and the Main Theorem.
- **Cilleruelo, Sharir, Sheffer**, arXiv:1306.0242 **[READ]**: Guth–Katz's Q bound is tight on the square grid; an
  n^{1-a} x n^a grid has Theta(n) distances. Nothing on dense subsets.
- **Sheffer's survey**: Problem 2 (characterise sets with O(n/sqrt(log n)) distances), Problem 23 (Erdős–Guy:
  subsets of the grid with no repeated distance), Problem 34 (N. Katz: few distances implies large additive energy?),
  Problem 35. In the pages read there is no problem asking for the minimum of D over n-point or dense subsets of Z^2.
  It records "every n point subset of the c sqrt n x c sqrt n integer lattice is near-optimal" (upper bound only).
- **Positive-density distance sets**: Magyar, Israel J. Math. 164 (2008) (d >= 5: all large multiples of q^2 are squared
  distances in A, as quoted in Palsson–Wang arXiv:2610.10665 **[READ]**); Lyall–Magyar, Israel J. Math. 240 (2020);
  Björklund–Bulinski, Comment. Math. Helv. 92 (2017) (indefinite forms, >= 3 variables); Fish, Proc. AMS 146 (2018);
  Bulinski–Fish, Discrete Anal. 2024; Goswami–Liu arXiv:2609.06782 (kZ inside {xy : (x,y) in E - E}, E in Z^2 dense);
  Skinner arXiv:2612.23845 (15 Dec 2026) **[READ]**, which covers forms rationally equivalent to x1 x2 + Q' and asks
  (Question 1) whether these are the only uniformly virtually recurrent quadratic forms: x^2 + y^2 is outside every
  result found. Palsson–Wang treat dimension-type lower bounds for Delta(A), A in Z^d, with no constants.
  Rice, *Binary quadratic forms in difference sets* (CANT III, Springer 2020, arXiv:1810.03680) and Fan–Lott,
  arXiv:2606.29185 **[READ]** concern one-dimensional A in [N] with A - A missing the values of a form: a different problem.
- Boldyriew et al., arXiv:2009.12450: distance *distributions* of subsets of the N x N grid, non-asymptotic; no lower
  bound of our type.

Assessment: I found no statement of D(S) >= (1-o(1)) c |S|/sqrt(log|S|) for positive-density S, nor of the weaker
D(S) >> |S|/sqrt(log |S|) for all dense S in Z^2 (Guth–Katz gives |S|/log|S|).
Recommended sentence: "The constant c and the conjecture that it is the truth for all planar sets are due to Balaji et
al. [1911.11688, Conj. 4.1]; lattice discs were computed there. To our knowledge the lower bound for arbitrary
subsets of positive density has not appeared; the nearest results concern multiplicities [Croot et al.] or the
recurrence of indefinite or split forms on difference sets of dense sets [Magyar; Björklund–Bulinski; Fish;
Goswami–Liu; Skinner]."

## C2. The norm Kneser inequality

Searched: alphaXiv and web (extended) for Kneser/Kemperman/Macbeath-type inequalities for images of A - A under a
quadratic or norm map in a finite ring or p-adic ring; "product of difference sets"; Bernays-type counts with
congruence conditions.

Found:
- At a split prime the norm is (x,y) -> xy on Z_p x Z_p, so the local two-set lemma is a statement about products of
  differences. Global, qualitative analogues: Fish (Proc. AMS 146 (2018) 3449-3453), Goswami–Liu (arXiv:2609.06782),
  Skinner (arXiv:2612.23845), Björklund–Fish (arXiv:2512.07106). None gives a measure inequality nu(N(X - X)) >= |X|.
  Shkredov, *On some multiplicative properties of large difference sets* (arXiv:2301.09206) treats A - A in Z/qZ,
  composite q (abstract only seen).
- Finite-field distance sets (Iosevich–Rudnev, Trans. AMS 359 (2007); recent sharp results in even dimension:
  arXiv:2610.01795, 2609.39876, abstracts only) bound |Q(E - E)| from |E| by Fourier analysis; at an inert prime our
  statement is the trivial case (N_* Haar = nu_p), so there is no overlap in content, but a referee will expect the
  pointer.
- Croot et al. (above): residue classes of A mod p against norms of A - A, in the opposite regime.
- Binary forms with congruence conditions / which lattices represent most or fewest integers: Bernays 1912; James
  1938; Pall 1943; Shanks–Schmid 1966; Odoni 1975 (Mathematika 22, 108-111: norms from a full module and values of
  binary forms); Fomenko 1998; Blomer 2004; Blomer–Granville 2006 (uniformity in the discriminant; sums of two
  squareful numbers); Moree–Osburn 2006; Brink–Moree–Osburn 2011 (principal forms X^2 + nY^2; from Shanks–Schmid's
  table as reproduced in Moree–Osburn, b_2 = 0.8729 is the largest listed Bernays constant; the theorem of BMO itself
  was not read: **[MEMORY]** it is that X^2 + 2Y^2 represents the most integers among X^2 + nY^2).
  These give the density of norms of a coset of an *ideal or module*; Theorem LG generalises this to arbitrary unions
  of residue classes, which I did not find stated, but it is the kind of statement that follows from Bernays/Odoni
  methods and should be presented as such ("a routine extension of Bernays's theorem; we include a proof").
Assessment: no prior statement found; the proof is elementary, so claim it modestly.
Recommended sentence: "We have not found Theorem NK in the literature. It is a measure-theoretic companion, for the
norm form, of the results on products of difference sets of Fish and Goswami–Liu, and its proof is elementary."

## C3. Exponential sums over lattice points on circles, averaged over the radius

Searched: alphaXiv (lattice points on circles, angular distribution, exponential sums averaged over radius); web for
Kátai–Környei, Erdős–Hall, Fainsilber–Kurlberg–Wennberg, arithmetic random waves covariance, Kátai criterion in Z[i].

Found:
- **Fainsilber, Kurlberg, Wennberg**, arXiv:math/0405171 **[READ via fetch]**. Prop. 6: for S(m,k) = sum over lattice
  points on |z|^2 = m of e^{ik theta}, 4 | k, k != 0: (1/X) sum_{m <= X} |S(m,k)| <= C (log X/(log|k|)^2)^{-(1-2/pi)},
  for log|k| <= b sqrt(log X). They remark that Kátai–Környei and Erdős–Hall bound the mean discrepancy with the
  weight 1/r(m) over the X/sqrt(log X) norms, "our method is similar". These are **angular (Hecke) characters**.
  Our Theorem E has **additive** characters e(theta . d) and the weight 1/r(n): same proof template (multiplicativity in
  n, Halberstam–Richert / Hall–Tenenbaum mean values), different character family, and minor/major arcs instead of
  k != 0. Say this explicitly.
- Kátai–Környei, Ann. Univ. Sci. Budapest. Eötvös Sect. Math. 19 (1976), 87-91 (1977); Erdős–Hall, Discrete Math. 200
  (1999), 87-94 (bibliographic data as given in FKW's reference list; papers not read).
- Additive twists sum_{|xi|^2 = n} e(xi . x) are the covariance function of arithmetic random waves (Rudnick–Wigman;
  Krishnapur–Kurlberg–Wigman; Benatar–Marinucci–Wigman arXiv:1710.06153; Granville–Wigman): results there are for
  individual n or density-one n at Planck scales, pointwise in x near 0, **[MEMORY/abstracts only]**; I did not find an
  average over n of |.|/r(n) for fixed x off major arcs. Kurlberg–Lester? "Poisson spacing statistics for lattice
  points on circles" (arXiv:2112.08522) is about spacings.
- Kátai's criterion: Kátai, *A remark on a theorem of H. Daboussi*, Acta Math. Hungar. 47 (1986), 223-225 **[MEMORY]**;
  Bourgain–Sarnak–Ziegler, *Disjointness of Moebius from horocycle flows*, in "From Fourier Analysis and Number
  Theory to Radon Transforms and Geometry", Dev. Math. 28, Springer 2013 (OpenAlex: 2012), 67-83 **[RECORD; pages
  MEMORY]**; Bergelson–Kułaga-Przymus–Lemańczyk–Richter, arXiv:1705.07322 (generalisation; title seen only).
Recommended sentence: "Angular equidistribution of the lattice points on almost all circles goes back to Kátai and
Környei and to Erdős and Hall; Fainsilber, Kurlberg and Wennberg bound the unweighted mean of the angular sums. Theorem E
is the analogue for additive characters; we have not found it stated."

## C4. Model sets from CM fields, the constant c_K, counting relative norms

Searched: alphaXiv (cut-and-project / model sets + distinct distances; Odoni; norm forms; relative norms); OpenAlex and
Cambridge Core for Odoni's papers.

Found:
- No paper on the number of distinct distances of cut-and-project sets (the alphaXiv hits are on visibility,
  bi-Lipschitz equivalence, substitution structure).
- g = 1: fully in Moree–Osburn (item 0.5), Conway–Sloane (J. Number Theory 39 (1991) 75-90, lattices in dimension
  >= 3), Kühnlein (Arch. Math. 67 (1996) 164-172), W. D. Smith's unpublished 1990 preprint "Few-distance sets and the
  second Erdős number" (cited in Moree–Osburn).
- Odoni, exact data **[RECORD: Cambridge Core / OpenAlex]**:
  * *The Farey density of norm subgroups of global fields (I)*, Mathematika 20 (1973) (pages not verified;
    doi 10.1112/S0025579300004733). Part (II) is S. D. Cohen and R. W. K. Odoni, Glasgow Math. J. (1977),
    doi 10.1017/S0017089500003037 (volume/pages not verified).
  * *On the norms of algebraic integers*, Mathematika 22 (1975), no. 1, 71-80, doi 10.1112/S0025579300004514. The
    Cambridge extract (formula is an image): the number of rational integers up to x that are norms of elements
    (integers) of K is given by a formula with positive parameters A(K), B(K), C(K), 0 < B(K) < 1, B(K) rational,
    determined by Galois groups attached to K and its normal hull. Mangerel (arXiv:2206.01947) quotes it as
    |N_K ∩ [1,X]| ≍ X prod_{p <= X, p not a norm}(1 - 1/p) and cites [Odoni, Thm 4.1] for the Chebotarev description.
    The exact display was not seen.
  * *On norms of integers in a full module of an algebraic number field and the distribution of values of binary
    integral quadratic forms*, Mathematika 22 (1975), no. 2, 108-111, doi 10.1112/S0025579300005945.
  * *A new equidistribution property of norms of ideals in given classes*, Acta Arith. 33 (1977), 53-63,
    doi 10.4064/aa-33-1-53-63 (content not read).
  * *Representations of algebraic integers by binary quadratic forms and norm forms from full modules of extension
    fields*, J. Number Theory 10 (1978), no. 3, 324-333, doi 10.1016/0022-314X(78)90028-8. **By its title this is the
    relative case (norms from K to k of a full module, counted among integers of k) and is the first place to look
    for our relative-norm count in boxes**; no abstract online, paper not read. Someone must read it before the CM
    theorem claims novelty for the counting step.
  * *The distribution of integral and prime-integral values of systems of full-norm polynomials and
    affine-decomposable polynomials*, Mathematika 26 (1979), 80-87, doi 10.1112/S0025579300009645.
  * *On the number of integral ideals of given norm and ray-class*, Mathematika (1991), doi 10.1112/S0025579300006537.
  Later work citing Odoni 1975 (Cambridge "cited by"): Coleman, *The Hooley–Huxley contour method for problems in
  number fields III: frobenian functions* (2001); Serre, *On a theorem of Jordan* (2003); Matei, *A geometric approach
  to counting norms in cyclic extensions of function fields* (2020); Mangerel (2023); Cherubini–Fazzari, *Hyperbolic
  angles from Heegner points* (arXiv:2206.08282). Also arXiv:2304.07399, *Densities of integer sets represented by
  quadratic forms* (abstract only).
Recommended sentence: "For g = 1 the constant is Bernays's, in the form of Moree and Osburn. Counting norms of
algebraic integers goes back to Odoni [Mathematika 1975; J. Number Theory 1978 for relative norms from full modules];
we need the count for integers of F in a box that are relative norms from O_K, with the leading constant, which we
derive from Delange's theorem [and compare with Odoni 1978 once read]. We know of no earlier work on distinct
distances in model sets."

## C5. Field-theoretic rigidity before Price; Erdős–Fishburn literature; commentary on Hexagon 2612.03581

- Erdős–Fishburn: see items 0.3, 0.4. Known values per Balaji et al. Thm 1.3: g(1..6) = 3, 5, 7, 9, 12, 13 (k <= 4
  Erdős–Fishburn; k = 5 Shinohara 2008 with uniqueness; k = 6 Wei 2012). Shinohara, Discrete Math. 308 (2008), no. 14,
  3048-3055; Wei, Electron. J. Combin. 19(4) (2012), #P38; Szöllősi–Östergård, Electron. J. Combin. 27(1) (2020),
  doi 10.37236/8565 (arXiv:1804.06040); Bao–Yu arXiv:2509.00880 (31 Aug 2025; lower bounds 16, 19, 21, 24, 27, ... for
  m = 7.., and their Conjecture 2 that g(7) = 16, g(8) = 19 with the stated configurations: our g(7), g(8) papers should
  cite it). Ahmed–Snevily, *Sparse distance sets in the triangular lattice*, Electron. J. Combin. 20(4) (2013), #P33,
  doi 10.37236/3263: abstract (paraphrased by the fetch tool, so check the original) says they argue that the
  Erdős–Fishburn conjecture for k >= 7 fails if g(k) is increasing. Balaji et al. Thm 2.1: g(k) = 2k+1 exactly for
  k in {1,2,3,4,6}.
- Field statements found: Kemnitz's characteristic / grid theorem for integral point sets (item 0.6); Kühnlein: a
  planar lattice is arithmetic iff it has 3 pairwise independent vectors of equal length (as quoted by Moree–Osburn);
  Solymosi–de Zeeuw, *On a question of Erdős and Ulam* (arXiv:0806.3095) and Greenfeld–Iliopoulou–Peluse, *On integer
  distance sets* (arXiv:2401.10821) on rational/integer distance sets (titles/abstracts only); arXiv:2612.20755
  (13 Dec 2026), *On rational distance sets in Euclidean space (Erdős Problem 212)*: a set with all distances in a
  finitely generated subfield of R lies in a real algebraic hypersurface (abstract only). Sheffer's survey Section 2
  lists what is known about near-optimal sets: lines with Omega(log n) points, at most O(n^{43/52}) points on a curve;
  no algebraicity statement. I found no "few distances implies number field" statement before Price, and no "field
  robustness" or Galois-conjugate statement for few-distance sets.
- Commentary on Hexagon 2612.03581: web searches (standard and extended, three phrasings), erdosproblems.com/89
  (stored copy: status open, no comments mentioning it; copy predates 18 Dec), sinapsi.wiki page on problem 89 (last
  updated July 2026). **Nothing found.** hexagonmath.org/list/2612 could not be fetched (server error).
Recommended sentence: "We are not aware of earlier results placing an arbitrary set with few distinct distances in a
number field; for sets with rational squared distances this is classical [Kemnitz]."

## C6. References cited from memory: what was verified

- **Louboutin, J. Number Theory 85 (2000), no. 2, 263-282**, MR1802716, doi 10.1006/jnth.2000.2545. Theorem 1 quoted
  identically by two sources: Louboutin's own RIMS Kôkyûroku 1160 (2000) 210-219 abridged version ("for a number
  field L of degree m > 1: Res_{s=1} zeta_L <= (e log d_L/(2(m-1)))^{m-1}", citing [Lou10, Th. 1] and [Lou15, Th. 1])
  and arXiv:2101.11853 eq. (4) ("the upper bound is due to Louboutin [22, Thm. 1]", for n_K >= 3). **Verified
  (secondary).** It holds for every number field of degree > 1, not only totally real ones. Same Kôkyûroku text, Thm 2
  (citing the Canad. J. paper): for a primitive ray class character chi of L of degree m:
  |L(1,chi)| <= 2 ((e/(2m)) log(d_L f_chi))^m; Thm 5: even primitive Dirichlet chi mod f > 1:
  |L(1,chi)| <= (log f + 0.05)/2. (OCR text; check constants in the published paper.) The companion paper:
  Louboutin, *Explicit upper bounds for residues of Dedekind zeta functions and values of L-functions at s = 1, and
  explicit lower bounds for relative class numbers of CM-fields*, Canad. J. Math. 53 (2001), doi 10.4153/CJM-2001-045-5
  (pages not verified; 1194-1222 **[MEMORY]**).
- **Ramaré, *Approximate formulae for L(1,chi)*, Acta Arith. 100 (2001), no. 3**, doi 10.4064/aa100-3-2 **[RECORD]**;
  pages 245-266 and the statements |L(1,chi)| <= (1/2) log q (even), <= (1/2) log q + 0.7082 (odd) are **[MEMORY]**.
- **Delange**, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) 71 (1954),
  doi 10.24033/asens.1023 **[RECORD]**; pages 213-242 **[MEMORY]**. Tenenbaum, *Introduction to Analytic and
  Probabilistic Number Theory*, 3rd ed., GSM 163, AMS 2015 **[RECORD]**; the theorem number (II.7.28) is **[MEMORY]**:
  check against the book.
- **Hecke**, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen. Zweite
  Mitteilung*, Math. Z. 6 (1920), doi 10.1007/BF01202991 **[RECORD]**; pages 11-51 **[MEMORY]**. Modern sources to
  check and cite by theorem number: Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Ch. 7;
  Iwaniec–Kowalski Thm 5.10/5.13 with §3.8; Lang, *Algebraic Number Theory*, Ch. XV. **None opened this session.**
- **Hall–Tenenbaum, *Divisors*, Cambridge Tracts in Math. 90, CUP 1988** (OpenAlex has only the BLMS review, 1989).
  Theorems 00 and 01 (Halberstam–Richert): **not verified**; someone with the book must copy the statements.
- **Iwaniec–Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004**, doi 10.1090/coll/053 **[RECORD]**;
  "Lemma 6.3 = fundamental lemma" is **[MEMORY]**.
- **Fundamental lemma over number fields** (candidates, records only): Rieger, *Verallgemeinerung der Siebmethode von
  A. Selberg auf algebraische Zahlkörper. I*, J. reine angew. Math. 199 (1958), doi 10.1515/crll.1958.199.208; Schaal,
  *Obere und untere Abschätzungen in algebraischen Zahlkörpern mit Hilfe des linearen Selbergschen Siebes*, Acta
  Arith. 13 (1968), 267-313, doi 10.4064/aa-13-3-267-313; Hinz–Lodemann, Monatsh. Math. 118 (1994),
  doi 10.1007/BF01301691. Simplest route: the combinatorial fundamental lemma (I–K Lemma 6.3) is a statement about
  sieve weights and applies to any multiplicative density, so cite it and say the weights are indexed by ideals.
- **Chevalley's ambiguous class number formula**: Chevalley, *Sur la théorie du corps de classes dans les corps finis
  et les corps locaux*, J. Fac. Sci. Univ. Tokyo 2 (1933), 365-476 (OpenAlex gives 1934; volume/pages **[MEMORY]**);
  modern statement and proof: Lemmermeyer, *The ambiguous class number formula revisited*, J. Ramanujan Math. Soc. 28
  (2013), arXiv:1309.1071 **[RECORD]**; Lang, *Cyclotomic Fields I and II*, Ch. 13, Lemma 4.1 **[MEMORY]**.
- **Roche-Newton–Rudnev**, *On the Minkowski distances and products of sum sets*, Israel J. Math. 209 (2015),
  doi 10.1007/s11856-015-1227-z **[RECORD]**; pages 507-526 **[MEMORY]**.
- **Moree–Osburn**, Enseign. Math. (2) 52 (2006), 361-380: confirmed by the reference lists of Balaji et al. and
  Brink et al. context; content **[READ]** from arXiv v2. Their (2.3) is Bernays's asymptotic with error
  O(x/(log x)^{1/2+delta}); the value 0.6389094054 is in their Section 4 table (n = 3), P(-3) in Section 2.
- **Brink–Moree–Osburn**, Abh. Math. Semin. Univ. Hambg. 81 (2011), 129-139, doi 10.1007/s12188-011-0059-y,
  arXiv:1003.1094 (data as in Sheffer's reference list) **[RECORD]**.
- **Bernays**: title as given by Moree–Osburn: *Über die Darstellung von positiven, ganzen Zahlen durch die
  primitiven, binären quadratischen Formen einer nicht-quadratischen Diskriminante*, Dissertation, Göttingen 1912.
  (Wang's preprint and our Document 1 use a shortened title: fix.)

## Verified reference list (BibTeX style). Fields marked (?) were not verified this session.

```
@misc{balaji-et-al, author={V. Balaji and O. Edwards and A. M. Loftin and S. Mcharo and L. Phillips and A. Rice and B. Tsegaye},
  title={Lattice configurations determining few distances}, note={arXiv:1911.11688v3 (2023); journal version, if any, not found in OpenAlex}}
@article{moree-osburn, author={P. Moree and R. Osburn}, title={Two-dimensional lattices with few distances},
  journal={Enseign. Math. (2)}, volume={52}, year={2006}, pages={361--380}, note={arXiv:math/0604163}}
@article{brink-moree-osburn, author={D. Brink and P. Moree and R. Osburn}, title={Principal forms $X^2+nY^2$ representing many integers},
  journal={Abh. Math. Semin. Univ. Hambg.}, volume={81}, year={2011}, pages={129--139}, doi={10.1007/s12188-011-0059-y}}
@article{moree-te-riele, author={P. Moree and H. J. J. te Riele}, title={The hexagonal versus the square lattice},
  journal={Math. Comp.}, volume={73}, year={2004}, pages={451--473}, doi={10.1090/S0025-5718-03-01556-4}}
@article{conway-sloane, author={J. H. Conway and N. J. A. Sloane}, title={Lattices with few distances},
  journal={J. Number Theory}, volume={39}, year={1991}, pages={75--90}, doi={10.1016/0022-314X(91)90035-A}}
@article{kuhnlein, author={S. K{\"u}hnlein}, title={Partial solution of a conjecture of Schmutz}, journal={Arch. Math.}, volume={67}, year={1996}, pages={164--172}, doi={10.1007/BF01268932}}
@phdthesis{bernays, author={P. Bernays}, title={{\"U}ber die Darstellung von positiven, ganzen Zahlen durch die primitiven, bin{\"a}ren quadratischen Formen einer nicht-quadratischen Diskriminante}, school={G{\"o}ttingen}, year={1912}}
@article{shanks-schmid, author={D. Shanks and L. P. Schmid}, title={Variations on a theorem of Landau. Part I}, journal={Math. Comp.}, volume={20}, year={1966}, pages={551--569}, doi={10.1090/S0025-5718-1966-0210678-1}}
@article{fomenko, author={O. M. Fomenko}, title={Distribution of values of Fourier coefficients for modular forms of weight 1}, journal={J. Math. Sci. (New York)}, volume={89}, year={1998}, pages={1050--1071}, doi={10.1007/BF02358541}}
@article{blomer, author={V. Blomer}, title={Binary quadratic forms with large discriminants and sums of two squareful numbers}, journal={J. reine angew. Math.}, volume={569}, year={2004}, pages={213--234}, doi={10.1515/crll.2004.027}}
@article{blomer-granville, author={V. Blomer and A. Granville}, title={Estimates for representation numbers of quadratic forms}, journal={Duke Math. J.}, volume={135}, year={2006}, pages={261--302}, doi={10.1215/S0012-7094-06-13522-6}}
@article{odoni-farey1, author={R. W. K. Odoni}, title={The Farey density of norm subgroups of global fields (I)}, journal={Mathematika}, volume={20}, year={1973}, pages={(?)}, doi={10.1112/S0025579300004733}}
@article{odoni-norms, author={R. W. K. Odoni}, title={On the norms of algebraic integers}, journal={Mathematika}, volume={22}, number={1}, year={1975}, pages={71--80}, doi={10.1112/S0025579300004514}}
@article{odoni-module, author={R. W. K. Odoni}, title={On norms of integers in a full module of an algebraic number field and the distribution of values of binary integral quadratic forms}, journal={Mathematika}, volume={22}, number={2}, year={1975}, pages={108--111}, doi={10.1112/S0025579300005945}}
@article{odoni-equi, author={R. W. K. Odoni}, title={A new equidistribution property of norms of ideals in given classes}, journal={Acta Arith.}, volume={33}, year={1977}, pages={53--63}, doi={10.4064/aa-33-1-53-63}}
@article{odoni-relative, author={R. W. K. Odoni}, title={Representations of algebraic integers by binary quadratic forms and norm forms from full modules of extension fields}, journal={J. Number Theory}, volume={10}, number={3}, year={1978}, pages={324--333}, doi={10.1016/0022-314X(78)90028-8}}
@article{odoni-systems, author={R. W. K. Odoni}, title={The distribution of integral and prime-integral values of systems of full-norm polynomials and affine-decomposable polynomials}, journal={Mathematika}, volume={26}, year={1979}, pages={80--87}, doi={10.1112/S0025579300009645}}
@misc{croot-et-al, author={E. Croot and J. Mao and C. Pohoata and A. Sheffer and C. H. Yip}, title={A combinatorial large sieve for Sidon sets, distances, and norm forms}, note={arXiv:2606.17487 (2026)}}
@misc{css, author={J. Cilleruelo and M. Sharir and A. Sheffer}, title={On lattices, distinct distances, and the Elekes--Sharir framework}, note={arXiv:1306.0242; Discrete Math. 336 (2014) 37--40 (?) journal data not verified}}
@misc{sheffer-survey, author={A. Sheffer}, title={Distinct distances: open problems and current bounds}, note={arXiv:1406.1949v3 (2018)}}
@article{magyar, author={{\'A}. Magyar}, title={On distance sets of large sets of integer points}, journal={Israel J. Math.}, volume={164}, year={2008}, pages={251--263}, doi={10.1007/s11856-008-0028-z}}
@article{lyall-magyar, author={N. Lyall and {\'A}. Magyar}, title={Distances and trees in dense subsets of $\mathbb{Z}^d$}, journal={Israel J. Math.}, volume={240}, year={2020}, pages={769--790}, doi={10.1007/s11856-020-2079-8}}
@article{bjorklund-bulinski, author={M. Bj{\"o}rklund and K. Bulinski}, title={Twisted patterns in large subsets of $\mathbb{Z}^N$}, journal={Comment. Math. Helv.}, volume={92}, year={2017}, pages={621--640}, doi={10.4171/CMH/420}}
@article{fish, author={A. Fish}, title={On product of difference sets for sets of positive density}, journal={Proc. Amer. Math. Soc.}, volume={146}, year={2018}, pages={3449--3453}}
@article{bulinski-fish, author={K. Bulinski and A. Fish}, title={Quantitative twisted patterns in positive density subsets}, journal={Discrete Anal.}, year={2024}, note={Paper No. 1, 17 pp.}, doi={10.19086/da.117029}}
@misc{goswami-liu, author={S. Goswami and C. Liu}, title={A uniform product-difference theorem for dense subsets of $\mathbb{Z}^2$}, note={arXiv:2609.06782 (2026)}}
@misc{skinner, author={S. Skinner}, title={On polynomial images of difference sets of large subsets of $\mathbb{Z}^d$}, note={arXiv:2612.23845 (15 Dec 2026)}}
@misc{palsson-wang, author={E. A. Palsson and J.-A. Wang}, title={On densities in the Erd{\H o}s--Falconer distance problems over the integers}, note={arXiv:2610.10665v2 (2026)}}
@misc{fkw, author={L. Fainsilber and P. Kurlberg and B. Wennberg}, title={Lattice points on circles and discrete velocity models for the Boltzmann equation}, note={arXiv:math/0405171; SIAM J. Math. Anal. 37 (2006) 1903--1922 (?) journal data from memory}}
@article{katai-kornyei, author={I. K{\'a}tai and I. K{\"o}rnyei}, title={On the distribution of lattice points on circles}, journal={Ann. Univ. Sci. Budapest. E{\"o}tv{\"o}s Sect. Math.}, volume={19}, year={1976}, pages={87--91 (1977)}, note={data from FKW's reference list}}
@article{erdos-hall, author={P. Erd{\H o}s and R. R. Hall}, title={On the angular distribution of Gaussian integers with fixed norm}, journal={Discrete Math.}, volume={200}, number={1-3}, year={1999}, pages={87--94}, doi={10.1016/S0012-365X(98)00329-X}}
@incollection{bsz, author={J. Bourgain and P. Sarnak and T. Ziegler}, title={Disjointness of Moebius from horocycle flows}, booktitle={From Fourier Analysis and Number Theory to Radon Transforms and Geometry}, series={Dev. Math.}, volume={28 (?)}, publisher={Springer}, year={2013 (OpenAlex: 2012)}, pages={67--83 (?)}, doi={10.1007/978-1-4614-4075-8_5}}
@article{erdos-fishburn, author={P. Erd{\H o}s and P. Fishburn}, title={Maximum planar sets that determine $k$ distances}, journal={Discrete Math.}, volume={160}, number={1-3}, year={1996}, pages={115--125}, doi={10.1016/0012-365X(95)00153-N}, note={Zbl 0868.52007}}
@article{shinohara, author={M. Shinohara}, title={Uniqueness of maximum planar five-distance sets}, journal={Discrete Math.}, volume={308}, number={14}, year={2008}, pages={3048--3055}, doi={10.1016/j.disc.2007.08.028}}
@article{wei, author={X. Wei}, title={A proof of Erd{\H o}s--Fishburn's conjecture for $g(6)=13$}, journal={Electron. J. Combin.}, volume={19}, number={4}, year={2012}, pages={\#P38}, doi={10.37236/2917}}
@article{ahmed-snevily, author={T. Ahmed and H. Snevily}, title={Sparse distance sets in the triangular lattice}, journal={Electron. J. Combin.}, volume={20}, number={4}, year={2013}, pages={\#P33}, doi={10.37236/3263}}
@article{szollosi-ostergard, author={F. Sz{\"o}ll{\H o}si and P. R. J. {\"O}sterg{\aa}rd}, title={Constructions of maximum few-distance sets in Euclidean spaces}, journal={Electron. J. Combin.}, volume={27}, number={1}, year={2020}, pages={\#P1.23 (?)}, doi={10.37236/8565}}
@misc{bao-yu, author={L.-R. Bao and W.-H. Yu}, title={Constructions of large $m$-distance sets on triangular lattice}, note={arXiv:2509.00880 (2025)}}
@book{kemnitz, author={A. Kemnitz}, title={Punktmengen mit ganzzahligen Abst{\"a}nden}, year={1988}, note={Habilitationsschrift, TU Braunschweig (?)}}
@article{louboutin-jnt, author={S. R. Louboutin}, title={Explicit bounds for residues of Dedekind zeta functions, values of $L$-functions at $s=1$, and relative class numbers}, journal={J. Number Theory}, volume={85}, number={2}, year={2000}, pages={263--282}, doi={10.1006/jnth.2000.2545}}
@article{louboutin-cjm, author={S. R. Louboutin}, title={Explicit upper bounds for residues of Dedekind zeta functions and values of $L$-functions at $s=1$, and explicit lower bounds for relative class numbers of CM-fields}, journal={Canad. J. Math.}, volume={53}, year={2001}, pages={1194--1222 (?)}, doi={10.4153/CJM-2001-045-5}}
@article{ramare, author={O. Ramar{\'e}}, title={Approximate formulae for $L(1,\chi)$}, journal={Acta Arith.}, volume={100}, number={3}, year={2001}, pages={245--266 (?)}, doi={10.4064/aa100-3-2}}
@article{delange, author={H. Delange}, title={G{\'e}n{\'e}ralisation du th{\'e}or{\`e}me de Ikehara}, journal={Ann. Sci. {\'E}cole Norm. Sup. (3)}, volume={71}, year={1954}, pages={213--242 (?)}, doi={10.24033/asens.1023}}
@article{hecke2, author={E. Hecke}, title={Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen. Zweite Mitteilung}, journal={Math. Z.}, volume={6}, year={1920}, pages={11--51 (?)}, doi={10.1007/BF01202991}}
@book{tenenbaum, author={G. Tenenbaum}, title={Introduction to Analytic and Probabilistic Number Theory}, edition={3rd}, series={Grad. Stud. Math.}, volume={163}, publisher={AMS}, year={2015}, doi={10.1090/gsm/163}}
@book{iwaniec-kowalski, author={H. Iwaniec and E. Kowalski}, title={Analytic Number Theory}, series={AMS Colloq. Publ.}, volume={53}, year={2004}, doi={10.1090/coll/053}}
@book{hall-tenenbaum, author={R. R. Hall and G. Tenenbaum}, title={Divisors}, series={Cambridge Tracts in Math.}, volume={90}, publisher={Cambridge Univ. Press}, year={1988}, note={theorem numbers 00, 01 not verified}}
@article{schaal, author={W. Schaal}, title={Obere und untere Absch{\"a}tzungen in algebraischen Zahlk{\"o}rpern mit Hilfe des linearen Selbergschen Siebes}, journal={Acta Arith.}, volume={13}, year={1968}, pages={267--313}, doi={10.4064/aa-13-3-267-313}}
@misc{lemmermeyer, author={F. Lemmermeyer}, title={The ambiguous class number formula revisited}, note={arXiv:1309.1071; J. Ramanujan Math. Soc. 28 (2013) (?) pages not verified}}
@article{roche-newton-rudnev, author={O. Roche-Newton and M. Rudnev}, title={On the Minkowski distances and products of sum sets}, journal={Israel J. Math.}, volume={209}, year={2015}, pages={507--526 (?)}, doi={10.1007/s11856-015-1227-z}}
```

## Not done (time)

Original texts not opened: Erdős–Fishburn 1996; Odoni's papers (only records and one extract); Kátai–Környei;
Erdős–Hall; Hall–Tenenbaum; Iwaniec–Kowalski; Ramaré; Louboutin's JNT paper itself; Brink–Moree–Osburn; Ahmed–Snevily
(abstract paraphrase only). Sheffer's survey pages 5, 8-9 were not returned by the reader. Alon offered to download
papers: the two that matter most are **Odoni, J. Number Theory 10 (1978) 324-333** and **Erdős–Fishburn 1996**.
