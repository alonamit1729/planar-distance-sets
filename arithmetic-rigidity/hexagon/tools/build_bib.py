#!/usr/bin/env python3
"""Write hexagon/parts-bib.tex: the merged bibliography of Parts II to IV.

Keys follow paper/quadratic-rigidity.tex where the same work appears there
(odoni-module -> odoni2, odoni-relative -> odoni3). Items whose key is in the bibliography
of quadratic-rigidity.tex are wrapped in \\ifpartonebib\\else ... \\fi, so that they are
left out when part1-bib.tex (which defines those keys) is loaded before this file.
The items DS, DSCM, DSNC, QR, doc2 (the source papers themselves) are removed.
"""
import re, os
HERE = os.path.dirname(os.path.abspath(__file__)); HEX = os.path.dirname(HERE)
PAPER = os.path.join(os.path.dirname(HEX), 'paper')
qr = open(os.path.join(PAPER, 'quadratic-rigidity.tex')).read()
QRKEYS = set(re.findall(r'\\bibitem\{([^}]*)\}', qr))

ITEMS = [
('astra', r"""ChatGPT-Astra, \emph{Products of local norm maps: two-set inequalities and
the equality cases with split primes}, research note, 19 December 2026 (communicated by
A.~Amit). Unrefereed."""),
('balaji', r"""V.~Balaji, O.~Edwards, A.~M.~Loftin, S.~Mcharo, L.~Phillips, A.~Rice and
B.~Tsegaye, \emph{Lattice configurations determining few distances}, arXiv:1911.11688v3
(2023)."""),
('bernays', r"""P.~Bernays, \emph{\"Uber die Darstellung von positiven, ganzen Zahlen
durch die primitiven, bin\"aren quadratischen Formen einer nicht-quadratischen
Diskriminante}, Dissertation, G\"ottingen, 1912."""),
('bjorklund-bulinski', r"""M.~Bj\"orklund and K.~Bulinski, \emph{Twisted patterns in
large subsets of $\Z^N$}, Comment. Math. Helv. 92 (2017), 621--640."""),
('bsz', r"""J.~Bourgain, P.~Sarnak and T.~Ziegler, \emph{Disjointness of Moebius from
horocycle flows}, in: From Fourier Analysis and Number Theory to Radon Transforms and
Geometry, Dev. Math. 28, Springer, 2013, 67--83."""),
('chatgpt-report', r"""ChatGPT (OpenAI), referee report on the drafts of this paper,
19 December 2026."""),
('chevalley', r"""C.~Chevalley, \emph{Sur la th\'eorie du corps de classes dans les
corps finis et les corps locaux}, J. Fac. Sci. Univ. Tokyo 2 (1933), 365--476."""),
('croot', r"""E.~Croot, J.~Mao, C.~Pohoata, A.~Sheffer and C.~H.~Yip, \emph{A
combinatorial large sieve for Sidon sets, distances, and norm forms}, arXiv:2606.17487
(2026)."""),
('delange', r"""H.~Delange, \emph{G\'en\'eralisation du th\'eor\`eme de Ikehara}, Ann.
Sci. \'Ecole Norm. Sup. (3) 71 (1954), 213--242."""),
('erdos46', r"""P.~Erd\H{o}s, \emph{On sets of distances of $n$ points}, Amer. Math.
Monthly 53 (1946), 248--250."""),
('erdos-fishburn', r"""P.~Erd\H{o}s and P.~Fishburn, \emph{Maximum planar sets that
determine $k$ distances}, Discrete Math. 160 (1996), 115--125. Not consulted."""),
('erdos-hall', r"""P.~Erd\H{o}s and R.~R.~Hall, \emph{On the angular distribution of
Gaussian integers with fixed norm}, Discrete Math. 200 (1999), 87--94."""),
('fkw', r"""L.~Fainsilber, P.~Kurlberg and B.~Wennberg, \emph{Lattice points on circles
and discrete velocity models for the Boltzmann equation}, SIAM J. Math. Anal. 37 (2006),
1903--1922. arXiv:math/0405171."""),
('fish', r"""A.~Fish, \emph{On product of difference sets for sets of positive
density}, Proc. Amer. Math. Soc. 146 (2018), 3449--3453."""),
('gardner', r"""R.~J.~Gardner, \emph{The Brunn--Minkowski inequality}, Bull. Amer.
Math. Soc. 39 (2002), 355--405."""),
('goswami-liu', r"""S.~Goswami and C.~Liu, \emph{A uniform product-difference theorem
for dense subsets of $\Z^2$}, arXiv:2609.06782 (2026)."""),
('gras', r"""G.~Gras, \emph{Class Field Theory: From Theory to Practice}, Springer,
2003."""),
('guth-katz', r"""L.~Guth and N.~H.~Katz, \emph{On the Erd\H{o}s distinct distances
problem in the plane}, Ann. of Math. (2) 181 (2015), 155--190."""),
('hall-tenenbaum', r"""R.~R.~Hall and G.~Tenenbaum, \emph{Divisors}, Cambridge Tracts in
Mathematics 90, Cambridge University Press, 1988."""),
('hecke', r"""E.~Hecke, \emph{Eine neue Art von Zetafunktionen und ihre Beziehungen
zur Verteilung der Primzahlen}, I: Math. Z. 1 (1918), 357--376; II: Math. Z. 6 (1920),
11--51."""),
('hooley', r"""C.~Hooley, \emph{On an almost-pure sieve}, Acta Arith. 66 (1994),
359--368. (Source of the method of Lemmas~\ref{cm:lem:comb} and \ref{cm:lem:mainterms};
the proofs there are self-contained.)"""),
('iwaniec-kowalski', r"""H.~Iwaniec and E.~Kowalski, \emph{Analytic Number Theory},
Amer. Math. Soc. Colloquium Publications 53, 2004."""),
('katai', r"""I.~K\'atai, \emph{A remark on a theorem of H.~Daboussi}, Acta Math.
Hungar. 47 (1986), 223--225."""),
('katai-kornyei', r"""I.~K\'atai and I.~K\"ornyei, \emph{On the distribution of lattice
points on circles}, Ann. Univ. Sci. Budapest. E\"otv\"os Sect. Math. 19 (1976), 87--91."""),
('kemnitz', r"""A.~Kemnitz, \emph{Punktmengen mit ganzzahligen Abst\"anden},
Habilitationsschrift, TU Braunschweig, 1988 (bibliographic data not verified; the result
is quoted from N.~Avdeev and E.~Lushina, arXiv:2407.08121, Theorem~2.9)."""),
('landau', r"""E.~Landau, \emph{\"Uber die Einteilung der positiven ganzen Zahlen in
vier Klassen nach der Mindestzahl der zu ihrer additiven Zusammensetzung erforderlichen
Quadrate}, Arch. Math. Phys. (3) 13 (1908), 305--312."""),
('lang-ant', r"""S.~Lang, \emph{Algebraic Number Theory}, 2nd edition, Springer, 1994."""),
('lang-cyc', r"""S.~Lang, \emph{Cyclotomic Fields I and II}, combined 2nd edition,
Springer, 1990."""),
('lll', r"""A.~K.~Lenstra, H.~W.~Lenstra and L.~Lov\'asz, \emph{Factoring polynomials
with rational coefficients}, Math. Ann. 261 (1982), 515--534."""),
('magyar', r"""\'A.~Magyar, \emph{On distance sets of large sets of integer points},
Israel J. Math. 164 (2008), 251--263."""),
('moree-osburn', r"""P.~Moree and R.~Osburn, \emph{Two-dimensional lattices with few
distances}, Enseign. Math. (2) 52 (2006), 361--380. arXiv:math/0604163."""),
('narkiewicz', r"""W.~Narkiewicz, \emph{Elementary and Analytic Theory of Algebraic
Numbers}, 3rd edition, Springer, 2004."""),
('neukirch', r"""J.~Neukirch, \emph{Algebraic Number Theory}, Springer, 1999."""),
('odoni2', r"""R.~W.~K.~Odoni, \emph{On norms of integers in a full module of an
algebraic number field and the distribution of values of binary integral quadratic
forms}, Mathematika 22 (1975), 108--111. Not consulted."""),
('odoni3', r"""R.~W.~K.~Odoni, \emph{Representations of algebraic integers by
binary quadratic forms and norm forms from full modules of extension fields}, J. Number
Theory 10 (1978), 324--333. Not consulted."""),
('prachar', r"""K.~Prachar, \emph{\"Uber Zahlen der Form $a^2+b^2$ in einer
arithmetischen Progression}, Math. Nachr. 10 (1953), 51--54."""),
('price', r"""L.~Price (GPT-6.3 Astra), \emph{A proof of the planar Erd\H{o}s distinct
distances conjecture}, Hexagon 2612.03581v1, 18 December 2026,
\url{https://hexagonmath.org/2612.03581v1}. Unrefereed."""),
('rosen', r"""M.~Rosen, \emph{A generalization of Mertens' theorem}, J. Ramanujan
Math. Soc. 14 (1999), 1--19."""),
('shanks-schmid', r"""D.~Shanks and L.~P.~Schmid, \emph{Variations on a theorem of
Landau. Part I}, Math. Comp. 20 (1966), 551--569."""),
('skinner', r"""S.~Skinner, \emph{On polynomial images of difference sets of large
subsets of $\Z^d$}, arXiv:2612.23845 (2026)."""),
('stark', r"""H.~M.~Stark, \emph{Some effective cases of the Brauer--Siegel theorem},
Invent. Math. 23 (1974), 135--152."""),
('tenenbaum', r"""G.~Tenenbaum, \emph{Introduction to Analytic and Probabilistic
Number Theory}, Cambridge University Press, 1995."""),
]
# bibliographic data that the source papers mark as quoted from memory or not rechecked
UNVERIFIED = ['bsz', 'chevalley', 'delange', 'erdos46', 'erdos-hall', 'fkw', 'gardner', 'gras', 'hecke',
              'hooley', 'katai', 'katai-kornyei', 'lang-cyc', 'magyar', 'prachar', 'rosen',
              'shanks-schmid', 'stark']
out = ['% Bibliography of Parts II to IV (generated by tools/build_bib.py).',
       '% Keys also defined in the bibliography of paper/quadratic-rigidity.tex (part1-bib.tex)',
       '% are skipped when \\ifpartonebib is true:',
       '%   ' + ', '.join(k for k, _ in ITEMS if k in QRKEYS),
       '% The source papers mark the bibliographic data of the following items as quoted from',
       '% memory or not rechecked against the source:',
       '%   ' + ', '.join(UNVERIFIED)]
for k, t in ITEMS:
    if k in QRKEYS:
        out.append('\\ifpartonebib\\else\n\\bibitem{%s} %s\n\\fi' % (k, t))
    else:
        out.append('\\bibitem{%s} %s' % (k, t))
open(os.path.join(HEX, 'parts-bib.tex'), 'w').write('\n'.join(out) + '\n')
print(len(ITEMS), 'items;', sum(k in QRKEYS for k, _ in ITEMS), 'shared with quadratic-rigidity.tex')
cited = set()
for f in ('part2.tex', 'part3.tex', 'part4.tex'):
    for m in re.finditer(r'\\cite\s*(?:\[[^\]]*\])?\s*\{([^{}]*)\}', open(os.path.join(HEX, f)).read()):
        cited |= {k.strip() for k in m.group(1).split(',')}
keys = {k for k, _ in ITEMS}
print('cited but no item:', sorted(cited - keys)); print('items never cited:', sorted(keys - cited))
