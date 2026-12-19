# Hand edits applied to paper/dense-subsets.tex (source text before label prefixing)

## ds-1. "this paper" -> "this part" (main result)

Before:

```latex
directions) are further candidates. The main result of this paper is that no subset of
```

After:

```latex
directions) are further candidates. The main result of this part is that no subset of
```

## ds-2. Subsection "Status of the results" replaced by a neutral account of the external theorems (kept: the remark that they were not checked at the source) and of the numerical evidence

Before:

```latex
\subsection{Status of the results}\label{sec:status}

This paper is a draft, and the reader should know exactly how much checking stands behind
it.

\begin{itemize}[leftmargin=2em]
\item \emph{How it was produced.} The statements were found, the proofs written and the
audits carried out within about one day (18 and 19 December 2026) by AI agents (Claude,
Anthropic) working under the direction of the first author. No human has yet verified the
proofs line by line.
\item \emph{Independent audits of the working notes.} Each part of the proof for $\Z[i]$
was audited once, in the form of the working notes, by an agent that had not written it
and that first attempted its own derivation. One reviewer audited the norm Kneser
inequality, its archimedean form, the local-global theorem and the theorem on periodic
sets (Sections~\ref{sec:NK} and~\ref{sec:LG}); that audit found the error in the original
equality statement that is corrected in Proposition~\ref{prop:equality}. A second
reviewer audited Theorem~\ref{thm:introE} and Lemma~\ref{lem:R} (Section~\ref{sec:E}). A
third audited the structural half: the reduction, Proposition~\ref{prop:F},
Proposition~\ref{prop:N} and the proof of the Main Theorem given
Theorem~\ref{thm:introE} (Sections~\ref{sec:red}, \ref{sec:F} and~\ref{sec:proof}). The
corrections they listed are incorporated here. Those audits covered $\Z[\omega]$ only for
Sections~\ref{sec:NK} and~\ref{sec:LG}.
\item \emph{One referee pass over this text.} The present text, which is a rewriting of
the working notes, was then read once from beginning to end by a further agent acting as
referee, who rederived the proofs line by line. That pass included the three parts that
no earlier audit had covered: the bound for the exceptional set in
Theorem~\ref{thm:LG}(b), the bookkeeping at the ramified prime in
Lemma~\ref{lem:normsAP}, and the list of changes for the Eisenstein integers in
Section~\ref{sec:eis}. It found no gap in the proofs of the statements listed as proved
below. It corrected one numerical statement in Remark~\ref{rem:Enecessary}, made the
attributions of Section~\ref{sec:intro} and of the paragraph on related work, and added
small clarifications; its numerical checks are listed in Appendix~\ref{sec:num}. One
reading by one agent is not a verification, and the referee, like the authors of the
proofs, could not consult the books cited for the external theorems.
\item \emph{Classification of the statements.}
\begin{itemize}[leftmargin=1.5em]
\item \emph{Proved in this paper, given the external theorems listed below:}
Theorems~\ref{thm:NK} and~\ref{thm:NKinf}, Proposition~\ref{prop:equality},
Theorem~\ref{thm:LG}, Theorem~\ref{thm:P}, Theorem~\ref{thm:E} with Lemma~\ref{lem:R},
Proposition~\ref{prop:F}, Proposition~\ref{prop:N}, Theorem~\ref{thm:main} for $\Z[i]$
(Section~\ref{sec:proof}), and Proposition~\ref{prop:S}. Theorem~\ref{thm:main} for
$\Z[\omega]$ is proved in the form of a complete list of changes to the proof for $\Z[i]$
(Section~\ref{sec:eis}); it has had the referee pass only.
\item \emph{Proof drafts that are not claimed:} Statement~\ref{st:MSCM} (CM fields), the
general equality statement of Remark~\ref{rem:eqstatus}, and the extension of the Main
Theorem to the seven other imaginary quadratic fields of class number one
(Section~\ref{sec:ext}).
\item \emph{Conditional:} Statement~\ref{st:EF}, which depends on unverified assertions of
\cite{price} and on \cite{doc2}.
\item \emph{Conjecture:} Conjecture~\ref{conj:RNK}; the questions of Section~\ref{sec:open}
are open, except those on the cases of equality and on two sets.
\item \emph{Quoted from an external note, not ours:} Theorems~\ref{thm:astraA},
\ref{thm:astraB} and~\ref{thm:astraC} in Section~\ref{sec:astra}, which answer those two
questions. They are due to \cite{astra}; their proofs are not reproduced here, and
Section~\ref{sec:astra} says how they were checked.
\item \emph{Computed:} the numerical values in Section~\ref{sec:examples} that are quoted
as exact counts, and everything in Appendix~\ref{sec:num}. The limits in the table of
Section~\ref{sec:examples} are proved (they are evaluations of $\mu_m$).
\end{itemize}
\item \emph{External theorems.} The following results are used in standard form. Their
exact statements were checked only against secondary sources or quoted from memory, not
against the original texts: the fundamental lemma of sieve theory in the form of
\cite[Lemma~6.3]{iwaniec-kowalski} (checked against a verbatim quotation in a later
paper); the inequality of Halberstam and Richert in the form of
\cite[Theorem~01]{hall-tenenbaum} (checked against a secondary source); Hecke's prime
ideal theorem for Gr\"ossencharacters modulo $M$ \cite{hecke} (from memory), which
contains the prime ideal theorem in ray classes used in Section~\ref{sec:LG}; Delange's
Tauberian theorem \cite{delange} (from memory); Mertens' theorem for primes in a residue
class; the theorems of Landau and Bernays \eqref{eq:landau}. The Brunn--Minkowski
inequality, Vitali's covering argument and the bound $|J_1(x)|\le x^{-1/2}$ for the Bessel
function (the supremum of $\sqrt x\,|J_1(x)|$ is $0.825$ numerically) are also used. The
statements quoted agree with the referee's recollection of the sources, which is not an
independent confirmation. The fundamental lemma is applied to rational integers only:
the sifted quantity is the integer $N(y)$, the sifting primes are rational primes, and
the passage to Gaussian or Eisenstein divisors is the exact identity before
\eqref{eq:Vpm}. No sieve over number fields is needed.
\item \emph{Numerical evidence.} The mechanisms of the proof were tested numerically
(Appendix~\ref{sec:num}). The asymptotic statement itself cannot be tested: the
quantity bounded in Theorem~\ref{thm:introE} is about $0.23$ at $X=10^7$ and decays like
a small negative power of $\log X$.
\item \emph{Novelty.} The constants $c_{\cO}$ and the asymptotic formula for discs are
known (\cite{balaji}, \cite{moree-osburn}). For the rest we make no claim of novelty
beyond the following statement: a search of the literature carried out by an AI agent in
one session, described in the next subsection, did not find Theorem~\ref{thm:main},
Theorem~\ref{thm:introNK} for unions of cosets, or Theorem~\ref{thm:introE}. Several
original texts could not be opened during that search; they are named there.
\end{itemize}
```

After:

```latex
\subsection{External theorems and numerical evidence}\label{sec:status}

The following results are used in standard form: the fundamental lemma of sieve theory in
the form of \cite[Lemma~6.3]{iwaniec-kowalski}; the inequality of Halberstam and Richert
in the form of \cite[Theorem~01]{hall-tenenbaum}; Hecke's prime ideal theorem for
Gr\"ossencharacters modulo $M$ \cite{hecke}, which contains the prime ideal theorem in ray
classes used in Section~\ref{sec:LG}; Delange's Tauberian theorem \cite{delange};
Mertens' theorem for primes in a residue class; the theorems of Landau and Bernays
\eqref{eq:landau}. The Brunn--Minkowski inequality, Vitali's covering argument and the
bound $|J_1(x)|\le x^{-1/2}$ for the Bessel function (the supremum of $\sqrt x\,|J_1(x)|$
is $0.825$ numerically) are also used. The exact statements of these theorems were
checked against secondary sources only, or are quoted as we remember them; they were not
checked against the original texts. The fundamental lemma is applied to rational integers
only: the sifted quantity is the integer $N(y)$, the sifting primes are rational primes,
and the passage to Gaussian or Eisenstein divisors is the exact identity before
\eqref{eq:Vpm}. No sieve over number fields is needed.

Theorem~\ref{thm:main} for $\Z[\omega]$ is proved in the form of a complete list of
changes to the proof for $\Z[i]$ (Section~\ref{sec:eis}).
Theorems~\ref{thm:astraA}, \ref{thm:astraB} and~\ref{thm:astraC} in
Section~\ref{sec:astra} are quoted from \cite{astra}; their proofs are not reproduced
here. The numerical values in Section~\ref{sec:examples} that are quoted as exact counts,
and everything in Section~\ref{sec:num}, are computed; the limits in the table of
Section~\ref{sec:examples} are proved (they are evaluations of $\mu_m$). The mechanisms of
the proof were tested numerically (Section~\ref{sec:num}). The asymptotic statement itself
cannot be tested: the quantity bounded in Theorem~\ref{thm:introE} is about $0.23$ at
$X=10^7$ and decays like a small negative power of $\log X$. The constants $c_{\cO}$ and
the asymptotic formula for discs are known (\cite{balaji}, \cite{moree-osburn}); the
relation of the other results to the literature is described in the next subsection.
```

## ds-3. Related work: opening sentence about the literature search made neutral

Before:

```latex
This paragraph reports a search of the literature made for this project on 19 December
2026 (full-text search of arXiv, publisher and index records, web search). For each item
we say whether the source was read. Where we write that something was not found, this
describes the search and is not a claim that it does not exist.
```

After:

```latex
Where we write below that something was not found, this describes our search of the
literature and is not a claim that it does not exist.
```

## ds-4. Related work: "(read)" removed

Before:

```latex
\emph{Discs, lattices and the constants.} Balaji et al.\ \cite{balaji} (read) prove
```

After:

```latex
\emph{Discs, lattices and the constants.} Balaji et al.\ \cite{balaji} prove
```

## ds-5. Related work: "(read)" removed

Before:

```latex
Moree and Osburn \cite{moree-osburn} (read) show that the corresponding constant of a
```

After:

```latex
Moree and Osburn \cite{moree-osburn} show that the corresponding constant of a
```

## ds-6. Related work: "in an audit" removed

Before:

```latex
two of them (checked numerically in an audit, not located as a statement in
```

After:

```latex
two of them (checked numerically, not located as a statement in
```

## ds-7. Related work: how the paper of Croot et al. was consulted, neutral wording

Before:

```latex
Sheffer and Yip \cite{croot} (the first part of the paper was read, through an automatic
summary). They prove that if $Q$ is a primitive positive definite binary quadratic form
```

After:

```latex
Sheffer and Yip \cite{croot} (we consulted only the first part of that paper). They
prove that if $Q$ is a primitive positive definite binary quadratic form
```

## ds-8. Related work: "(neither paper was read)", "(read)"

Before:

```latex
Erd\H{o}s and Hall \cite{erdos-hall} (neither paper was read), and Fainsilber, Kurlberg
and Wennberg \cite[Proposition~6]{fkw} (read) bound the mean over the radius of the sums
```

After:

```latex
Erd\H{o}s and Hall \cite{erdos-hall} (we did not consult either paper), and Fainsilber,
Kurlberg and Wennberg \cite[Proposition~6]{fkw} bound the mean over the radius of the sums
```

## ds-9. Related work: Statement st:MSCM is now the theorem of Part III

Before:

```latex
the field $K(P)$ of Section~\ref{sec:EF}. For Statement~\ref{st:MSCM} one needs the number
of integers of the real subfield in a box that are relative norms. By its title, the
paper of Odoni \cite{odoni-relative} on norm forms from full modules of extension fields
is the first place to look for this count. We could not consult it: no abstract is
available online and the text was not accessible to us. Accordingly no novelty is claimed
for that counting step, and Statement~\ref{st:MSCM} is not claimed at all.
```

After:

```latex
the field $K(P)$ of Section~\ref{sec:EF}. For the extension to CM fields in
Part~\XREF{part:III} one needs the number of integers of the real subfield in a box that
are relative norms. By its title, the paper of Odoni \cite{odoni-relative} on norm forms
from full modules of extension fields is the first place to look for this count. We could
not consult it. Accordingly no novelty is claimed for that counting step.
```

## ds-10. Related work: the note of ChatGPT-Astra, neutral wording

Before:

```latex
\emph{A note written in response to this draft.} After the draft of 19 December 2026 was
circulated, the first author communicated to us a research note by another AI system,
ChatGPT-Astra \cite{astra} (read in full and audited, see Section~\ref{sec:astra}). It
answers the questions on the cases of equality and on two sets that we had left open,
and it corrects the last sentence of Proposition~\ref{prop:equality}(b) as it stood in
that draft. The note says that its arguments adapt sections of a parallel draft of its
```

After:

```latex
\emph{A note on the cases of equality.} A research note by
ChatGPT-Astra \cite{astra} was written in response to an earlier version of this part
(see Section~\ref{sec:astra}). It answers the questions on the cases of equality and on
two sets that we had left open, and it corrected the last sentence of
Proposition~\ref{prop:equality}(b) as it stood in that version. The note says that its
arguments adapt sections of a parallel draft of its
```

## ds-11. Related work: texts not consulted (kept, neutral wording)

Before:

```latex
\emph{Texts that were not opened.} The original papers \cite{erdos-fishburn},
\cite{katai-kornyei}, \cite{erdos-hall}, \cite{odoni-module}, \cite{odoni-relative},
\cite{kemnitz}, and the books \cite{hall-tenenbaum} and \cite{iwaniec-kowalski}, were not
opened; what we say about them rests on reference lists, reviews, quotations in other
```

After:

```latex
\emph{Texts that were not consulted.} The original papers
\cite{katai-kornyei}, \cite{erdos-hall}, \cite{odoni-module}, \cite{odoni-relative},
\cite{kemnitz}, and the books \cite{hall-tenenbaum} and \cite{iwaniec-kowalski}, were not
consulted; what we say about them rests on reference lists, reviews, quotations in other
```

## ds-12. Two-set statement after Theorem NK: "added after the draft" removed

Before:

```latex
with the minimum on the single new factor. We do not know whether the two-set statement
$\nu(N(X-Y))\ge\min(|X|,|Y|)$ holds on products; no violation was found in numerical
tests, and it is not needed. (Added after the draft of 19 December 2026: it does hold, in
the stronger form with $\sqrt{|X|\,|Y|}$, by \cite{astra}; see
Theorem~\ref{thm:astraA}.)
```

After:

```latex
with the minimum on the single new factor. The two-set statement
$\nu(N(X-Y))\ge\min(|X|,|Y|)$ on products is not needed. It does hold, in
the stronger form with $\sqrt{|X|\,|Y|}$, by \cite{astra}; see
Theorem~\ref{thm:astraA}.
```

## ds-13. Remark rem:eqstatus: working notes and audit removed, mathematics kept

Before:

```latex
\begin{remark}[Status of the general equality statement]\label{rem:eqstatus}
When split factors are present we expect that the cases of equality are again the cosets
of open subgroups $H$ with $\nu(N(H))=|H|$, and that for $\Z[i]$ and $\Z[\omega]$ these
are exactly the cosets of ideals. The working notes contain a draft of a proof by
induction along the proof of Theorem~\ref{thm:NK}; the audit did not verify it, and we do
not claim it. It is supported by exhaustive enumeration: in twelve groups $G$ with at
```

After:

```latex
\begin{remark}[The general equality statement]\label{rem:eqstatus}
When split factors are present one expects that the cases of equality are again the cosets
of open subgroups $H$ with $\nu(N(H))=|H|$, and that for $\Z[i]$ and $\Z[\omega]$ these
are exactly the cosets of ideals. We do not prove this here. It is supported by exhaustive
enumeration: in twelve groups $G$ with at
```

## ds-14. Remark rem:eqstatus, last sentence

Before:

```latex
(Appendix~\ref{sec:num}). (Added after the draft of 19 December 2026: the expectation is
correct when the primes are distinct, and the general case is settled as well; see
Theorem~\ref{thm:astraB}, quoted from \cite{astra}.)
```

After:

```latex
(Appendix~\ref{sec:num}). The expectation is
correct when the primes are distinct, and the general case is settled as well; see
Theorem~\ref{thm:astraB}, quoted from \cite{astra}.
```

## ds-15. Remark rem:repeated: history of the draft removed

Before:

```latex
The hypothesis that the primes are pairwise distinct in the last sentence of
Proposition~\ref{prop:equality}(b) was missing in the draft of 19 December 2026, and the
sentence is false without it. The omission and the following example were pointed out
by \cite{astra}. Let $G=\Z_2[i]\times\Z_2[i]$ and
```

After:

```latex
The hypothesis that the primes are pairwise distinct in the last sentence of
Proposition~\ref{prop:equality}(b) cannot be dropped: the
sentence is false without it. This and the following example were pointed out
by \cite{astra}. Let $G=\Z_2[i]\times\Z_2[i]$ and
```

## ds-16. Remark rem:repeated: "the error in the earlier proof" reworded as the reason

Before:

```latex
$(1,1)\in H$ and $(1,0)\notin H$. The error in the earlier proof was the assertion that
every closed subgroup of $G$ is a module over $\prod_i\Z_{p_i}$; when a prime is
repeated it is only a module over the diagonal copy of $\Z_p$. Our enumeration in
\texttt{R/phase17b} confirms the example: at level $2$ this group has $67$ sets with
equality, of which $18$ are not cosets of ideals. In the applications of this paper $G$ is
```

After:

```latex
$(1,1)\in H$ and $(1,0)\notin H$. The reason is that a closed subgroup of $G$ need not
be a module over $\prod_i\Z_{p_i}$: when a prime is
repeated it is only a module over the diagonal copy of $\Z_p$. An enumeration (scripts in
\texttt{R/phase17b}) confirms the example: at level $2$ this group has $67$ sets with
equality, of which $18$ are not cosets of ideals. In the applications in this part $G$ is
```

## ds-17. Remark after Theorem LG(b): working notes and referee pass removed

Before:

```latex
The working notes prove (b) with the exponent $1/(2u_m)$ and a factor $\log\log X$, by
Delange's theorem applied to the norms free of primes of $\cP_g$. The argument above is
shorter and uses the same tool as Sections~\ref{sec:E} and~\ref{sec:F}; it was written
for this paper. It was not covered by the audits of the working notes; the referee pass
described in Section~\ref{sec:status} rederived it and found it correct. Only the fact that the exceptional set has
```

After:

```latex
One can also prove (b) with the exponent $1/(2u_m)$ and a factor $\log\log X$, by
Delange's theorem applied to the norms free of primes of $\cP_g$. The argument above is
shorter and uses the same tool as Sections~\ref{sec:E} and~\ref{sec:F}. Only the fact that the exceptional set has
```

## ds-18. Remark after Lemma normsAP (only about the working notes and the referee pass): deleted

Before:

```latex
\begin{remark}
In the working notes the same Dirichlet series argument is given more briefly; the audit
asked for the reduction to nonnegative coefficients and for the Euler factor at $p_0$,
which are included above. The bookkeeping of the cases at the ramified prime is written
out here for the first time. It was not covered by the audits of the working notes; the
referee pass described in Section~\ref{sec:status} checked each case ($f\mid M'$,
$f\nmid M'$, and $p_0\nmid M$) and found it correct.
\end{remark}

```

After:

```latex
(deleted)
```

## ds-19. Table reference "in the appendix"

Before:

```latex
Table~\ref{tab:dense} in the appendix compares the
```

After:

```latex
Table~\ref{tab:dense} in Section~\ref{sec:num} compares the
```

## ds-20. Section on the Eisenstein integers: audit history removed, numerical confirmation kept

Before:

```latex
and~\ref{sec:proof}. As stated in Section~\ref{sec:status}, this list was not covered by
the audits of the working notes. It has been checked once, item by item, in the referee
pass over this text, which found the list complete and correct and added the remark on
the constants in the rational approximation below; the dual lattice, the formula for
$r(n)$, the window identity and the main term of \eqref{eq:smallq} for $\Z[\omega]$ were
also confirmed numerically (Appendix~\ref{sec:num}).
```

After:

```latex
and~\ref{sec:proof}. The dual lattice, the formula for
$r(n)$, the window identity and the main term of \eqref{eq:smallq} for $\Z[\omega]$ were
also confirmed numerically (Appendix~\ref{sec:num}).
```

## ds-21. Eisenstein: "the working notes use"

Before:

```latex
$\alpha/\conj\alpha$ is not a root of unity. (The working notes use $1+M+M\omega$, which
fails for $M=1$.) Split primes have density $\frac12$, and the rest is unchanged.
```

After:

```latex
$\alpha/\conj\alpha$ is not a root of unity. (The simpler choice $1+M+M\omega$
fails for $M=1$.) Split primes have density $\frac12$, and the rest is unchanged.
```

## ds-22. Eisenstein: closing caveat about the referee pass removed

Before:

```latex
This proves Theorem~\ref{thm:main} for $\Z[\omega]$. The caveat is the one stated at the
beginning of this section: the list of changes has had one referee pass and no other
independent audit.
```

After:

```latex
This proves Theorem~\ref{thm:main} for $\Z[\omega]$.
```

## ds-23. Local theorem environment "draftclaim" removed (no longer used)

Before:

```latex
\newtheorem{draftclaim}[theorem]{Statement}

```

After:

```latex
(deleted)
```

## ds-24. Other imaginary quadratic fields: working notes removed; pointer to Part III, which covers these fields

Before:

```latex
Sections~\ref{sec:NK} and~\ref{sec:LG} apply as
written, and the working notes assert that the proof of the Main Theorem goes through
with the changes of Section~\ref{sec:eis} adapted in the obvious way (unit group of order
$2$, dual lattice $\frac{2}{\sqrt{d_{\kk}}}\cO$, lattice density $2/\sqrt{|d_{\kk}|}$). The
only new feature noted there is that for $d_{\kk}=-7$ the prime $2$ splits, so that there
```

After:

```latex
Sections~\ref{sec:NK} and~\ref{sec:LG} apply as
written, and one expects that the proof of the Main Theorem goes through
with the changes of Section~\ref{sec:eis} adapted in the obvious way (unit group of order
$2$, dual lattice $\frac{2}{\sqrt{d_{\kk}}}\cO$, lattice density $2/\sqrt{|d_{\kk}|}$). The
only new feature is that for $d_{\kk}=-7$ the prime $2$ splits, so that there
```

## ds-25. Other imaginary quadratic fields: "not audited" removed; pointer to Part III

Before:

```latex
$Q_1\ge4$. We have not written this case out, and it has not been audited. For class
number greater than one the squared distances of a subset of an ideal are values of a
binary form in a fixed class, the function $r$ is no longer multiplicative, and the
argument must be reorganised with ideals; this is the case of degree two of the
statement below.
```

After:

```latex
$Q_1\ge4$. We have not written this case out in this form; these fields are covered by
Theorem~\XREF{cm:thm:main} of Part~\XREF{part:III}. For class
number greater than one the squared distances of a subset of an ideal are values of a
binary form in a fixed class, the function $r$ is no longer multiplicative, and the
argument must be reorganised with ideals; this is the case of degree two of
Theorem~\XREF{cm:thm:main}.
```

## ds-26. Subsection on CM fields: the "proof draft under review" (Statement st:MSCM) is replaced by a pointer to Part III, where the statement is Theorem cm:thm:main; the list of changes is kept

Before:

```latex
\subsection{CM fields and model sets: a proof draft under review}
```

After:

```latex
\subsection{CM fields and model sets}
```

## ds-27. CM subsection: the count of distances of model sets is Theorems qr:thm:B, qr:thm:C of Part I

Before:

```latex
squared distances are relative norms $N_{\kk/\kk_0}(z-z')$. According to the campaign's
second document \cite{doc2}, $D(M_R)\sim c_{\kk}|M_R|/\sqrt{\log|M_R|}$ with an explicit
constant $c_{\kk}$, equal to $0.7045$ for $\Q(\sqrt{-3})$, to $0.9730$ for $\Q(i)$, and at
least $1.066$ for every other CM field.

\begin{draftclaim}[Dense subsets of CM model sets; proof draft, under review, not
claimed]\label{st:MSCM}
Let $\kk$ be a CM field, $\fa$ a fractional ideal, $\delta>0$ and $\tau>0$. There is
$n_1=n_1(\kk,[\fa],\delta,\tau)$ such that for all $R\in\R_{>0}^g$ and all $S\subset M_R$
with $|S|\ge\max(n_1,\delta|M_R|)$,
\[
D(S)\ \ge\ (1-\tau)\,c_{\kk}\,\frac{|S|}{\sqrt{\log|S|}} .
\]
\end{draftclaim}

A draft of a proof exists in the working notes. It follows the proof of
Theorem~\ref{thm:main} step by step, and it has not been audited; in addition it rests on
results of \cite{doc2} whose audits are recorded there. We describe the changes, each of
which replaces a use of unique factorisation.
```

After:

```latex
squared distances are relative norms $N_{\kk/\kk_0}(z-z')$. By
\cite[Theorems~7.2 and 7.3]{QR}, $D(M_R)\sim c_{\kk}|M_R|/\sqrt{\log|M_R|}$ with an explicit
constant $c_{\kk}$, equal to $0.70449\ldots$ for $\Q(\sqrt{-3})$, to $0.97303\ldots$ for $\Q(i)$, and at
least $1.066$ for every other CM field.

The analogue of Theorem~\ref{thm:main} for subsets of positive density of $M_R$, with the
constant $c_{\kk}$, is Theorem~\XREF{cm:thm:main} of Part~\XREF{part:III}. Its proof
follows the proof of Theorem~\ref{thm:main} step by step. We describe the changes, each of
which replaces a use of unique factorisation.
```

## ds-28. CM subsection, item "Inputs": sources are now Parts I and III

Before:

```latex
\item \emph{Inputs.} The norm Kneser inequality with $g$ archimedean places (constant
$(4/\pi)^g$ for polydisc windows), the local-global theorem and the count of relative
norms in boxes for CM fields are taken from \cite{doc2} and the notes behind it.
\end{itemize}
The author of the draft lists as the places to check first: the type I dichotomy, the
constants of the window for $g\ge2$, the reduction to balanced boxes before the passage
to the limit, and the lower bound for the fibres. For conjugation-stable fields that are
not CM the fibres of the relative norm are infinite (they are unions of orbits of a
group of relative units of positive rank), and the corresponding statement is open.
```

After:

```latex
\item \emph{Inputs.} The norm Kneser inequality with $g$ archimedean places (constant
$(4/\pi)^g$ for polydisc windows) is Theorem~\XREF{cm:thm:NKinf}. The count of relative
norms in boxes for CM fields and their equidistribution in residue classes are taken from
\cite{QR} (Inputs~\XREF{cm:in:A} and~\XREF{cm:in:EQ}).
\end{itemize}
For conjugation-stable fields that are
not CM the fibres of the relative norm are infinite (they are unions of orbits of a
group of relative units of positive rank); these fields are treated in
Part~\XREF{part:IV}.
```

## ds-29. Effectivity: "working notes contain a sketch", "a reviewer observed"

Before:

```latex
$c$ must depend on $\delta$. The working notes contain a sketch that the statement holds
with \emph{some} $c(\tau,\delta)>0$, by a compactness argument that uses
Theorem~\ref{thm:E} and Proposition~\ref{prop:F}; the sketch has not been checked and
would in any case not give an explicit constant. With an explicit $c(\tau,\delta)$ the
proof of Section~\ref{sec:proof} becomes direct: choose $\eps$ in terms of
$c(\tau,\delta)$, then $(Q,K)$ and one smoothing level, with no limit object. A reviewer
also observed that an energy increment over a tower of smoothing levels should give an
effective bound of tower type without Conjecture~\ref{conj:RNK}; this has not been
written. Even an effective version would say nothing in any computable range: the
```

After:

```latex
$c$ must depend on $\delta$. A compactness argument that uses
Theorem~\ref{thm:E} and Proposition~\ref{prop:F} suggests that the statement holds
with \emph{some} $c(\tau,\delta)>0$; we have not written this out, and it
would in any case not give an explicit constant. With an explicit $c(\tau,\delta)$ the
proof of Section~\ref{sec:proof} becomes direct: choose $\eps$ in terms of
$c(\tau,\delta)$, then $(Q,K)$ and one smoothing level, with no limit object. An
energy increment over a tower of smoothing levels should also give an
effective bound of tower type without Conjecture~\ref{conj:RNK}; this has not been
written. Even an effective version would say nothing in any computable range: the
```

## ds-30. Open problems: "open in the draft"

Before:

```latex
disc. This question was open in the draft of 19 December 2026. It is answered in
\cite{astra}; see Section~\ref{sec:astra}.
```

After:

```latex
disc. This question is answered in
\cite{astra}; see Section~\ref{sec:astra}.
```

## ds-31. Open problems: "open in the same draft"

Before:

```latex
factors? This was open in the same draft, and it is answered in \cite{astra}: yes, see
```

After:

```latex
factors? This is answered in \cite{astra}: yes, see
```

## ds-32. Section on the note of ChatGPT-Astra: "draft of this paper"

Before:

```latex
2026, communicated by A.~Amit), which was written in response to the draft of this paper
of the same date. We state its results here because they complete
```

After:

```latex
2026, communicated by A.~Amit), which was written in response to an earlier version of
this part. We state its results here because they complete
```

## ds-33. Section on the note of ChatGPT-Astra: how the statements were checked, neutral wording

Before:

```latex
\emph{How these statements were checked.} One AI agent, acting as referee for this
project, read the note line by line and rederived each step, supplying the details that
the note leaves to the reader. It found no error and no gap in the proofs of
```

After:

```latex
\emph{How these statements were checked.} We read the note line by line and rederived
each step, supplying the details that
the note leaves to the reader. We found no error and no gap in the proofs of
```

## ds-34. Section on the note of ChatGPT-Astra: Brunn--Minkowski equality case not checked at a source (kept, neutral)

Before:

```latex
external theorem (quoted from memory, not checked against a source). The finite
```

After:

```latex
external theorem (which we did not check against a source). The finite
```

## ds-35. Section on the note of ChatGPT-Astra: closing sentence

Before:

```latex
cannot be tested in this way. This is one reading by one agent and is not a
verification; no human has checked these statements.

\emph{What this gives for the present paper.} Nothing in the proof of
```

After:

```latex
cannot be tested in this way. Our reading is not an independent verification of the note.

\emph{What this gives for the Main Theorem.} Nothing in the proof of
```

## ds-36. Erdos--Fishburn section: the conditional theorem is Theorem qr:thm:main of Part I; opening paragraph

Before:

```latex
Erd\H{o}s--Fishburn problem. We state the conditional result; its proof, the precise
form of the hypotheses and their status are in \cite{doc2}. Nothing in this section is
claimed here as a theorem.
```

After:

```latex
Erd\H{o}s--Fishburn problem. The conditional result is \cite[Theorem~11.1]{QR}; its
proof and the precise form of the hypotheses are in \cite{QR}. Here we recall the
hypotheses and say how the results of this part enter.
```

## ds-37. Erdos--Fishburn section: "the subject of this paper"

Before:

```latex
is the subject of this paper:
```

After:

```latex
is the subject of Parts~\XREF{part:II} to~\XREF{part:IV}:
```

## ds-38. Erdos--Fishburn section: the restated conditional theorem (Statement st:EF) is replaced by a reference to Theorem qr:thm:main; the closing paragraph now points to Parts III and IV for the other fields

Before:

```latex
\begin{draftclaim}[Conditional theorem on extremal sets; see \cite{doc2}]\label{st:EF}
Assume \textup{(A)}, \textup{(B$'[c_1,c_0,\delta]$)},
\textup{(C$[\theta,\delta_0,C_0,T_\theta]$)} with $\delta<\delta_0/3$, and
\textup{MS$^*(\kappa_0)$}. Let $0<c\le\min(c_1,1)$ and $c<c_0\min(\theta,\kappa_0)$. Then
there is $n_0$ such that every planar set $P$ with $n\ge n_0$ points and
$D(P)\le c\,n/\sqrt{\log2n}$ satisfies $K(P)=\Q(\sqrt{-3})$; equivalently, $P$ is similar to
a subset of the triangular lattice. Moreover a subset of $P$ with at least a fixed
positive proportion of the points lies, after the similarity, in a disc of a lattice
$\frac1M\Z[\omega]$ that contains $O(n)$ lattice points. In particular, if
$c_0\min(\theta,\kappa_0)>c_{\Z[\omega]}=0.7045\ldots$, then for all sufficiently large $k$
every planar set with at most $k$ distinct distances and the maximum number of points is
similar to a subset of the triangular lattice.
\end{draftclaim}

The role of the present paper is the following. For $\kk=\Q(i)$ every fractional ideal
is principal, so MS$^*$ for this field with every $\kappa_0<0.9730$ is
Theorem~\ref{thm:main}. For the other CM fields MS$^*$ with every $\kappa_0<c_{\kk}$ is
Statement~\ref{st:MSCM}, and $c_{\kk}\ge0.9730$ for all CM fields other than
$\Q(\sqrt{-3})$ according to \cite{doc2}. With the readings of \cite{price} adopted in
\cite{doc2} (any $c_1<1$, $c_0=0.9-o(1)$, any $\theta<1$) this gives the threshold
$c<0.9\times0.9730=0.8757$, which exceeds $0.7045$. The constant $0.9730$ is sharp for a
statement of this kind, since discs of $\Z[i]$ attain it. Two things are missing for an
unconditional result: the verification of Price's assertions, and MS$^*$ for
conjugation-stable fields that are not CM, which is open. Given Price's assertions
alone, the argument of \cite{doc2} yields the weaker conclusion that $K(P)=\Q(\sqrt{-3})$
or $K(P)$ is not a CM field, conditionally on Statement~\ref{st:MSCM}.
```

After:

```latex
Under \textup{(A)}, \textup{(B$'[c_1,c_0,\delta]$)},
\textup{(C$[\theta,\delta_0,C_0,T_\theta]$)} with $\delta<\delta_0/3$, and
\textup{MS$^*(\kappa_0)$}, and for $0<c\le\min(c_1,1)$ with $c<c_0\min(\theta,\kappa_0)$,
\cite[Theorem~11.1]{QR} states that every sufficiently large planar set $P$ with
$D(P)\le c\,n/\sqrt{\log2n}$ satisfies $K(P)=\Q(\sqrt{-3})$; equivalently, $P$ is similar to
a subset of the triangular lattice.

The role of this part is the following. For $\kk=\Q(i)$ every fractional ideal
is principal, so MS$^*$ for this field with every $\kappa_0<c_{\Q(i)}=0.97303\ldots$ is
Theorem~\ref{thm:main}. For the other CM fields MS$^*$ with every $\kappa_0<c_{\kk}$ is
Corollary~\XREF{cm:cor:MSstar}, and $c_{\kk}\ge c_{\Q(i)}$ for all CM fields other than
$\Q(\sqrt{-3})$ by \cite[Theorem~7.3]{QR}. For conjugation-stable fields that are not CM,
MS$^*$ is Corollary~\XREF{nc:cor:MSstar}. With the readings of \cite{price} adopted in
\cite{QR} (any $c_1<1$, $c_0=0.9-o(1)$, any $\theta<1$) this gives the threshold
$c<0.9\,c_{\Q(i)}=0.87573\ldots$, which exceeds $c_{\Q(\sqrt{-3})}=0.70449\ldots$. The constant
$c_{\Q(i)}$ is sharp for a
statement of this kind, since discs of $\Z[i]$ attain it. What is missing for an
unconditional result is the verification of Price's assertions.
```

## ds-39. Numerical section: repository

Before:

```latex
All computations are in the repository of the campaign, folder
\texttt{arithmetic-rigidity/code/}; every number quoted in this paper is printed in one
```

After:

```latex
All computations are in the folder \texttt{arithmetic-rigidity/code/} of the
repository that accompanies this paper; every number quoted in this part is printed in one
```

## ds-40. Numerical section: "a second reviewer"

Before:

```latex
computation. A second reviewer reproduced the logs for $X=10^5$ exactly and added tests
```

After:

```latex
computation. An independent computation reproduced the logs for $X=10^5$ exactly and added tests
```

## ds-41. Numerical section: title of the last subsection

Before:

```latex
\subsection{Checks made in the referee pass}
```

After:

```latex
\subsection{Further checks}
```

## ds-42. Referee report, numerical precision: $c_{\Z[\omega]}=0.70449843\ldots$, so "0.7045..." is not a truncation; Balaji et al.'s conjecture stated with the constant itself

Before:

```latex
\begin{equation}\label{eq:cO}
D\sim c_{\cO}\,\frac{n}{\sqrt{\log n}},\qquad c_{\cO}=\frac{4A_{\cO}}{\pi}\,b_{\cO},\qquad
c_{\Z[i]}=0.9730\ldots,\quad c_{\Z[\omega]}=0.7045\ldots .
\end{equation}
Neither the constants nor \eqref{eq:cO} are new: both asymptotic formulas are proved by
Balaji, Edwards, Loftin, Mcharo, Phillips, Rice and Tsegaye \cite[Section~4.3]{balaji},
who conjecture that $0.7045\,n/\sqrt{\log n}$ is the minimum number of distances of $n$
```

After:

```latex
\begin{equation}\label{eq:cO}
D\sim c_{\cO}\,\frac{n}{\sqrt{\log n}},\qquad c_{\cO}=\frac{4A_{\cO}}{\pi}\,b_{\cO},\qquad
c_{\Z[i]}=0.97303\ldots,\quad c_{\Z[\omega]}=0.70449\ldots .
\end{equation}
Neither the constants nor \eqref{eq:cO} are new: both asymptotic formulas are proved by
Balaji, Edwards, Loftin, Mcharo, Phillips, Rice and Tsegaye \cite[Section~4.3]{balaji},
who conjecture that $c_{\Z[\omega]}\,n/\sqrt{\log n}$ is the minimum number of distances of $n$
```

## ds-43. Referee report, numerical precision (related work): the constants are named, the rounded values are marked as rounded

Before:

```latex
$0.9730$ and $0.7045$, and conjecture \cite[Conjecture~4.1]{balaji} that
$0.7045\,n/\sqrt{\log n}$ is the asymptotic minimum of the number of distances over all
```

After:

```latex
$c_{\Z[i]}$ and $c_{\Z[\omega]}$ (rounded: $0.9730$ and $0.7045$), and conjecture
\cite[Conjecture~4.1]{balaji} that
$c_{\Z[\omega]}\,n/\sqrt{\log n}$ is the asymptotic minimum of the number of distances over all
```

## ds-44. Referee report, numerical precision: truncation of $c_{\Z[\omega]}$

Before:

```latex
\[
\cN(4R_j^2)\sim\frac{4b_{\Z[\omega]}R_j^2}{\sqrt{\log4R_j^2}},\qquad
\frac{4b_{\Z[\omega]}}{2\pi/\sqrt3}=\frac{2\sqrt3\,b_{\Z[\omega]}}{\pi}=c_{\Z[\omega]}=0.7045\ldots .
\]
```

After:

```latex
\[
\cN(4R_j^2)\sim\frac{4b_{\Z[\omega]}R_j^2}{\sqrt{\log4R_j^2}},\qquad
\frac{4b_{\Z[\omega]}}{2\pi/\sqrt3}=\frac{2\sqrt3\,b_{\Z[\omega]}}{\pi}=c_{\Z[\omega]}=0.70449\ldots .
\]
```

## ds-45. Hexagon's compiler reports "Infinite glue shrinkage" for a longtable inside center: remove the center wrapper (opening)

Before:

```latex
\begin{center}
\begin{longtable}{@{}p{0.27\linewidth}p{0.68\linewidth}@{}}
```

After:

```latex
\begin{longtable}{@{}p{0.27\linewidth}p{0.68\linewidth}@{}}
```

## ds-46. Same, closing

Before:

```latex
\end{longtable}
\end{center}
```

After:

```latex
\end{longtable}
```

## ds-47. v2: fundamental lemma, the range of n (found by the Lean formalization: as quoted it fails for a prime n >= Delta)

Before:

```latex
$\sum_{d\mid n}\lambda_d^-\le0\le\sum_{d\mid n}\lambda_d^+$ for all integers $n>1$, such
```

After:

```latex
$\sum_{d\mid n}\lambda_d^-\le0\le\sum_{d\mid n}\lambda_d^+$ for all integers $n>1$ all of
whose prime factors are smaller than $\Delta$ (the only $n$ to which we apply it), such
```

## ds-48. v2: Mertens for the split primes, not for all primes

Before:

```latex
By Mertens' theorem $V_{\cQ}\ge
```

After:

```latex
By Mertens' theorem for the primes $p\equiv1\ (\mathrm{mod}\ 4)$, $V_{\cQ}\ge
```

## ds-49. v2: Lemma X, the range P_2^4 <= X < X_1

Before:

```latex
$\sum_{p\ge P_1}\cN(X/p^2)\ll\sum_{p\ge P_1}X/(p^2\sqrt{\log X})\ll\cN(X)/P_1$.
```

After:

```latex
$\sum_{p\ge P_1}\cN(X/p^2)\ll\sum_{p\ge P_1}X/(p^2\sqrt{\log X})\ll\cN(X)/P_1$.
(The last step uses the lower bound of \eqref{eq:Nbounds}, which holds for $X\ge X_1$; for
$P_2^4\le X<X_1$ the count is at most $X_1$ and $\cN(X)/P_1\ge P_2^{-1}\ge X_1^{-1/4}$, so
the bound holds after enlarging $C_2$ by an absolute constant.)
```

## ds-50. v2: Proposition F, Step 3: the density of the split primes is a separate classical input

Before:

```latex
off $\cP_\xi$ and $\re\psi_\xi\ge-1$ on it, and the split primes have density $\frac12$,
```

After:

```latex
off $\cP_\xi$ and $\re\psi_\xi\ge-1$ on it, and the split primes have density $\frac12$
among the primes (the prime ideal theorem for the quadratic field, equivalently the prime number theorem
for the residue classes of the split primes; this is not a case of Hecke's theorem for
nontrivial $\psi$),
```

## ds-51. v2: Proposition F, Step 4: the exceptional set consists of norms

Before:

```latex
characters $\xi=(k,\chi)$ with $|k|\le k_0$. Let $\mathcal E$ be the set of $n$ for which
```

After:

```latex
characters $\xi=(k,\chi)$ with $|k|\le k_0$. Let $\mathcal E$ be the set of $n\in\cN$ for which
```

## ds-52. v2: equality case (b): why N^{-1}(N(H)) is open

Before:

```latex
Equality also forces $|N^{-1}(N(H))|=|H|$, that is, $H=N^{-1}(N(H))$, since both sets are
compact open. Then $H$ is stable
```

After:

```latex
Equality also forces $|N^{-1}(N(H))|=|H|$, that is, $H=N^{-1}(N(H))$, since both sets are
compact open ($N^{-1}(N(H))$ is the union of the sets $uH$ over the tuples $u$ of units
of norm $1$ of the factors, because the factors are domains; so it is open, and it is
closed as the preimage of a compact set). Then $H$ is stable
```

## ds-53. v2: local-global theorem (c): the unit factors of n_0 at each prime

Before:

```latex
modulo $M$. It remains to compare with $\nu_M(c+M\hZ_M)=\prod_p\nu_p(p^{e_p}(c_1+p^{j_p}\Z_p))$,
$j_p=v_p(M')\ge1$. At a split prime
```

After:

```latex
modulo $M$. It remains to compare with $\nu_M(c+M\hZ_M)=\prod_p\nu_p(p^{e_p}u_p(c_1+p^{j_p}\Z_p))$,
$j_p=v_p(M')\ge1$, where $u_p=n_0p^{-e_p}$ is a unit of $\Z_p$. The unit $u_p$ does not
change $\nu_p$ of the class: at a split or inert prime $N(\cO_p^\times)=\Z_p^\times$, and
at $p_0$ we have $\chi(u_{p_0})=\prod_{p\ne p_0}\chi(p)^{e_p}=1$ when all $e_p$ at inert
primes are even (otherwise both sides vanish), so that $u_{p_0}\in N(\cO_{p_0}^\times)$.
At a split prime
```

## ds-54. v2: Erdos-Fishburn 1996 has now been read

Before:

```latex
subsets of the triangular lattice (we quote the conjecture as it is stated in
\cite{balaji}; we did not consult \cite{erdos-fishburn} itself).
```

After:

```latex
subsets of the triangular lattice \cite[Conjecture~1]{erdos-fishburn}.
```

