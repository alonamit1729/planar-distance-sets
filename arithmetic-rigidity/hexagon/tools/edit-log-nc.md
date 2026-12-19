# Hand edits applied to paper/dense-subsets-nc.tex (source text before label prefixing)

## nc-1. "The constant of this paper"

Before:

```latex
This is the constant $m_K$ of \cite[(12.1)]{QR}. The constant of this paper is
```

After:

```latex
This is the constant $m_K$ of \cite[(12.1)]{QR}. The constant of this part is
```

## nc-2. Theorem nc:thm:main, last sentences: "proved in this paper given", "quoted from memory" (kept in neutral wording)

Before:

```latex
theorem is proved in this paper given the classical theorems listed in
Section~\ref{sub:cited}, whose statements are quoted from memory, and given those lemmas
of \cite{DSCM} and \cite{DS} that are cited by number in the text and apply without
change. No further hypothesis is used.
```

After:

```latex
proof uses the classical theorems listed in
Section~\ref{sub:cited}, whose statements were not checked at a source, and those lemmas
of \cite{DSCM} and \cite{DS} that are cited in the text and apply without
change. No further hypothesis is used.
```

## nc-3. After the theorem: "an earlier version of this paper"

Before:

```latex
(Theorem~\ref{lem:twoset}); an earlier version of this paper proved the theorem with
$m_K$ in place of $\kappa_K$, from weaker forms of these inequalities.
```

After:

```latex
(Theorem~\ref{lem:twoset}); weaker forms of these inequalities give the theorem with
$m_K$ in place of $\kappa_K$.
```

## nc-4. "subject to the status described in"

Before:

```latex
$\kappa_0=0.9730$, with no exceptional field, subject to the status described in
Section~\ref{sub:status}. The thresholds $n_1$ depend on $K_0$, the class of $\fa$ and
```

After:

```latex
$\kappa_0=0.9730$, with no exceptional field, given the theorems named in
Section~\ref{sub:status}. The thresholds $n_1$ depend on $K_0$, the class of $\fa$ and
```

## nc-5. Remark nc:rem:routes: project history removed, the mathematical content (other routes exist, none is used) kept

Before:

```latex
\begin{remark}[Earlier partial routes]\label{rem:routes}
Before the sharp constant was known, the notes of this project bounded $m_K$ itself from
below, signature by signature: by auxiliary functions with computer certificates and
lists of totally real fields of small discriminant when $F$ is totally real, and by
tables of small Mahler measures and an explicit form of Dobrowolski's bound when $l=0$
and $s=1$; a bound for sextic fields was claimed and not reviewed; and infinitely many
signatures with $s\ge1$ stayed open. These routes are recorded in
\texttt{journal/N-phase13-remaining-signatures.md} and
\texttt{journal/N-phase15-complex-places.md} with their audits. \emph{None of them is
used in this paper}, and no statement here depends on them. An earlier version of
Corollary~\ref{cor:MSstar} listed the signatures that those routes did not cover; the
list is now empty.
\end{remark}
```

After:

```latex
\begin{remark}[Other routes]\label{rem:routes}
One can also try to bound $m_K$ itself from
below, signature by signature: by auxiliary functions with computer certificates and
lists of totally real fields of small discriminant when $F$ is totally real, and by
tables of small Mahler measures and an explicit form of Dobrowolski's bound when $l=0$
and $s=1$. Such routes leave infinitely many
signatures with $s\ge1$ open. \emph{None of them is
used here}, and no statement here depends on them.
\end{remark}
```

## nc-6. Subsection "Status" replaced by a neutral subsection: the list of transferred statements and the list of classical theorems are kept; the remark that the classical theorems were not checked at a source is kept in neutral wording, with the remark on Chevalley's formula taken from item 10 of the deleted subsection "Where to look first"; production history, review paragraphs and lists of probabilities are deleted

Before:

```latex
\subsection{Status}\label{sub:status}

\paragraph{Proved here, with complete proofs.} Theorem~\ref{thm:EQ} (norms by type) and
Lemma~\ref{lem:T}; the algebra of the fibres modulo $U^1$ and reduced representatives
(Section~\ref{sec:alg}, except Lemma~\ref{lem:fibre}(c)); the counting
lemma~\ref{lem:count}; the identity and the reduction (Lemmas~\ref{lem:identity},
\ref{lem:red}); Theorem~\ref{thm:E} given Lemmas~\ref{lem:R} and \ref{lem:X}; the sharp
two-set inequalities (Theorem~\ref{lem:twoset}(b), (c), given the Brunn--Minkowski
inequality in dimension $2$) and Theorem~\ref{thm:NKinf}; the fibre measure and
Lemma~\ref{lem:fibreprops}(b), (d) and the archimedean part of (c);
Steps 1, 4 and 6 of Proposition~\ref{prop:F}; Steps 2 and 3 of
Proposition~\ref{prop:limit} and the deduction of Theorem~\ref{thm:main}
(Section~\ref{sec:proof}); Proposition~\ref{prop:D}; and, given the classical theorems
(CNF), (Ch), ($\Xi$), (Mk), all of Section~\ref{sec:kappa}: the class number form of
$m_K$ (Proposition~\ref{prop:23}), the residue bound (Lemma~\ref{lem:residue}), the
packing bound for units of relative norm $1$ (Theorem~\ref{thm:packing}), the two lower
bounds (Theorems~\ref{thm:l0} and \ref{thm:l1}), Theorem~\ref{thm:kappa} and
Corollary~\ref{cor:MSstar}.

\paragraph{Proved by transfer from \cite{DSCM} and \cite{DS}.} The following are used in
```

After:

```latex
\subsection{Transferred statements and classical theorems}\label{sub:status}

\paragraph{Proved by transfer from \cite{DSCM} and \cite{DS}.} The following are used in
```

## nc-7. Status, transfer paragraph: closing sentences

Before:

```latex
\emph{Lemma~\ref{lem:R} is the largest of these transfers and
the one a reader should recheck first} (Section~\ref{sub:referee}). The paper \cite{DSCM} was audited once by an independent reader,
who found no gap (\texttt{journal/R-phase12-ms-cm-audit.md}). An error there would be
inherited here.

\paragraph{Given classical theorems, quoted from memory.} Hecke's theorem for
```

After:

```latex
Lemma~\ref{lem:R} is the largest of these transfers.

\paragraph{Classical theorems.} The proofs use Hecke's theorem for
```

## nc-8. Status, classical theorems: remark that they were not checked at a source (kept, neutral); Chevalley's formula

Before:

```latex
\emph{No source was opened while writing this paper. Every statement of this kind is
marked \mem{} where it is stated, in Section~\ref{sub:cited}, and is still to be checked
at a source.} No proof here depends on a theorem number being right. Of these, Chevalley's
formula in the form (Ch) is the one whose exact statement matters most and is least
standard; see Section~\ref{sub:referee}, item~10.

\paragraph{No longer used.} The earlier lower bounds for $m_K$ (computer certificates,
lists of fields, tables of Mahler measures, the unreviewed bound for sextic fields) are
not used anywhere; see Remark~\ref{rem:routes}.
```

After:

```latex
These theorems are stated in Section~\ref{sub:cited}. \emph{They are quoted as we
remember them: no source was consulted while writing this part, and every statement of
this kind is still to be checked
at a source.} No proof here depends on a theorem number being right. Of these, Chevalley's
formula in the form (Ch) is the one whose exact statement matters most and is least
standard. It is needed in exactly the form stated: ordinary class groups, the product of
ramification indices over all places with the real places that become complex counted,
and the unit index $[\cO_F^\times:\cO_F^\times\cap N(K^\times)]$. An error by a factor $2$
there would change \eqref{eq:23} by that factor, and the bounds $1.307$ and $1.533$ would
become $0.653$ and $0.766$, below $0.94673$; so Corollary~\ref{cor:MSstar} does depend on
the exact form. We verified (Ch), in the form stated, by counting the classes fixed by
$\tau$ in $11\,624$ fields (Section~\ref{sub:numerics}); this is evidence for the form of
the statement, not a substitute for a source.
```

## nc-9. Status: paragraphs "How this paper was produced" and "Review" (with the lists of probabilities) deleted

Before:

```latex
\paragraph{How this paper was produced.} The first version was written by an AI agent in
two sittings from the campaign's notes\\ \texttt{journal/N-phase12-ms-nc-dense.md} and
\texttt{journal/N-phase11-ms-nc.md},\\ with the audit
\texttt{journal/R-phase12-nc-audit.md}; it proved Theorem~\ref{thm:main} with the
constant $m_K$. The present version was made on 19 December 2026 by an editor session
(an AI agent) from four further notes and their audits:
\begin{itemize}[leftmargin=2em,itemsep=1pt]
\item \texttt{journal/N-phase15-complex-places.md} (Theorems~15.1, 15.2 and
Corollary~15.3 there are Theorem~\ref{lem:twoset}(b), (c) and the constant $\kappa_K$
of Theorem~\ref{thm:main} here), audited in\\ \texttt{journal/R-phase16-two-set-audit.md};
\item \texttt{journal/N-phase16-last-signatures.md} (Lemmas~16.A, 16.B, Theorems~16.1,
16.2 and Corollary~16.3 there are Lemmas~\ref{lem:vol}, \ref{lem:avoid},
Theorems~\ref{thm:packing}, \ref{thm:l0} and \ref{thm:kappa} here), audited in
\texttt{journal/R-phase17-packing-audit.md};
\item \texttt{journal/N-phase13-remaining-signatures.md}, Section~1.1 (Theorem~13b.1
there is Theorem~\ref{thm:l1} here), audited in
\texttt{journal/R-phase14-signatures-audit.md};
\item \texttt{journal/N-phase9-non-cm.md}, Section~2.1 (Lemmas~9.3 to 9.5 and inequality (2.3)
there are Proposition~\ref{prop:23} and Lemma~\ref{lem:residue} here), audited in\\
\texttt{journal/R-phase10-non-cm-audit.md} and derived again in the audit of the
packing bound.
\end{itemize}
The changes are listed in \texttt{journal/W-phase18-nc-paper-update.md}.
Section~\ref{sec:referee} lists where a referee should look first.

\paragraph{Review.} All readers were AI agents that took no part in writing the text
they read. \emph{No human has read this paper.}
\begin{itemize}[leftmargin=2em,itemsep=2pt]
\item \emph{Sections 1 to 5 of the first version} (audit A,
\texttt{journal/R-phase14-nc-paper-audit-A.md}), with the parts of \cite{DSCM} that are
transferred there: no error or gap. Probabilities: Theorem~\ref{thm:EQ} true as stated
$0.97$; Section~\ref{sec:EQ} a complete proof of it, given the classical theorems (H),
(D), (N), (P), (WA), (SW), $0.92$; Lemma~\ref{lem:R} correct $0.95$;
Lemmas~\ref{lem:fibre}, \ref{lem:reduced}, \ref{lem:count} and \ref{lem:X} correct
$0.96$. Sections~\ref{sec:not} to \ref{sec:sieve} are unchanged since that audit,
except for the new items (BM), (CNF), (Ch), ($\Xi$), (Mk), (Kr) in
Section~\ref{sub:cited}.
\item \emph{Sections 6 to 12 of the first version} (audit B,
\texttt{journal/R-phase14-nc-paper-audit-B.md}), taking Sections 3 to 5 and the cited
lemmas of \cite{DSCM} as given: no error or gap. Probabilities: the theorem with the
constant $m_K$ true as stated $0.93$; Sections 6 to 12 a complete proof of it, given
the inputs, $0.88$. The corrections requested by audits A and B were made
(\texttt{journal/W-phase15-nc-paper-fixes.md}). Sections~\ref{sec:setup},
\ref{sec:E}, \ref{sec:F} and the proof of Proposition~\ref{prop:limit} are unchanged
since that audit. In Sections~\ref{sec:NK}, \ref{sec:proof} and \ref{sec:cons} the
constant was changed; see the last item.
\item \emph{The sharp two-set inequalities} (\texttt{journal/R-phase16-two-set-audit.md},
an audit of the note, not of this text): both theorems correct and their proofs
complete, every displayed line derived again, the integrals checked to $30$ digits, no
counterexample in numerical searches. Probabilities: Lorentzian inequality $0.98$;
complex inequality $0.97$; that the constant of the first version becomes
$2^l6^sm_K$ when the new inequalities are inserted (the two-set inequality is used
once per place, in the form with the minimum, in the proof of
Theorem~\ref{thm:NKinf}, and nowhere else) $0.95$, given the first version.
\item \emph{The packing bound and the lower bound for $l=0$}
(\texttt{journal/R-phase17-packing-audit.md}, an audit of the note): correct, after two
rounding corrections that are made here ($1.533$ and $1.2158$ in
Theorem~\ref{thm:l0}). Probabilities: Lemmas~\ref{lem:vol} and \ref{lem:avoid} $0.99$;
Theorem~\ref{thm:packing} $0.98$; Theorem~\ref{thm:l0} $0.97$ given
Proposition~\ref{prop:23}, Lemma~\ref{lem:residue} and the sharp constant;
Theorem~\ref{thm:kappa} $0.96$ given its inputs, about $0.90$ with them. The same audit
derived Proposition~\ref{prop:23} and Lemma~\ref{lem:residue} again for $l=0$ and
arbitrary $w_K$, and tested every inequality on $1347$ fields.
\item \emph{The lower bound for $l\ge1$} (\texttt{journal/R-phase14-signatures-audit.md},
an audit of the note): Theorem~\ref{thm:l1} correct, probability $0.96$; the constant
$0.15925$ in it is not the best the proof gives.
Proposition~\ref{prop:23} and Lemma~\ref{lem:residue}: audited as statements of the
notes in \texttt{journal/R-phase10-non-cm-audit.md} (correct; tested on $4924$ pairs
$(F,q)$).
\item \emph{The present text of Section~\ref{sub:twoset} and of
Section~\ref{sec:kappa}, and the changes made to state the sharp constant}
(\texttt{journal/R-phase19-nc-paper-new-sections.md}; one reader, on 19 December 2026).
Read line by line as typeset: Lemmas~\ref{lem:sections} to \ref{lem:hyp}, both proofs
of Theorem~\ref{lem:twoset}(b), (c) and the proof of optimality; the induction of
Theorem~\ref{thm:NKinf} (the two-set inequality is used once for each place, for two
compact sections with unweighted Lebesgue measure, in the form with the minimum); the
last display of Section~\ref{sec:proof} and the upper bounds of
Proposition~\ref{prop:D} (both give exactly $\kappa_K=2^l6^sm_K$ with $m_K$ as in
\eqref{eq:mK}); all of Section~\ref{sec:kappa}, including the determinant computation
of Lemma~\ref{lem:reg}(b) and the power series bound for the complex factor in
Theorem~\ref{thm:packing}, the two proofs that are organised differently from the
notes; and the deduction of Corollary~\ref{cor:MSstar} from
\cite[Definition~10.1]{QR}. No error or gap was found, and every constant agrees with
the audited notes. One statement about the numerical searches was wrong and is
corrected: the smallest value of $\kappa_K^2$ found is $7.596$ (discriminant $-507$,
$l=1$), not $47.99$, which is the smallest value found with $l=0$. Chevalley's formula
(Ch), Lemma~\ref{lem:chev}, \eqref{eq:cnf1}, \eqref{eq:23} and
Theorem~\ref{thm:kappa} were tested on $11\,624$ fields with $h_F>1$, $r$ up to $6$
and $e$ up to $4$ included, without a failure (Section~\ref{sub:numerics}).
Probabilities given by this reader: Theorem~\ref{lem:twoset}(b) and (c) true $0.98$
and $0.97$; Section~\ref{sub:twoset} a complete proof of them, given (BM), $0.96$;
Section~\ref{sec:kappa} a complete proof of Theorem~\ref{thm:kappa}, given (CNF),
(Ch), ($\Xi$), (Mk), (Kr), (N), $0.96$; (Ch) correct in the form stated $0.98$;
Theorem~\ref{thm:kappa} true $0.97$; Corollary~\ref{cor:MSstar} true $0.85$, the
difference being the risk in Theorem~\ref{thm:main} itself.
\item \emph{Not read by anyone but the editor who typeset it:} the abstract, this
section and Section~\ref{sec:referee}, apart from the passages named above.
\end{itemize}
What the review did not do: the classical theorems were stated from memory by the
writers and by the referees and are \emph{still to be checked at a source}: Hecke's
theorem in the generality used here, Delange's theorem with an exponent that is not an
integer and with an additional holomorphic term, Hasse's norm theorem, and for
Section~\ref{sec:kappa} the class number formula, Chevalley's formula (Ch) and the
monotonicity ($\Xi$). Theorem~\ref{thm:EQ} was not tested numerically with $r=0$ and
$s\ge1$ together, with $h_F>1$, or with a nontrivial group $\cG$.
```

After:

```latex
Theorem~\ref{thm:EQ} was not tested numerically with $r=0$ and
$s\ge1$ together, with $h_F>1$, or with a nontrivial group $\cG$.
```

## nc-10. Cited theorems: opening sentence (kept, neutral wording)

Before:

```latex
All statements in this subsection are quoted from memory; none was checked at a source.
```

After:

```latex
All statements in this subsection are quoted as we remember them; none was checked at a source.
```

## nc-11. "the rest of the paper"; referee report: the section is independent of Parts I and III, and the passage from balanced boxes to the boxes of Inputs cm:in:A, cm:in:EQ is written out

Before:

```latex
This section proves the count of relative norms that the rest of the paper uses. For
CM fields it contains \cite[Inputs~2.1 and 2.2]{DSCM}; the proof follows
\cite[Section~7]{QR}, with the cone of totally positive elements replaced by a compact
group that remembers signs and arguments, and with local conditions at finite places.
It uses (H) for $F$ and for class characters of $K$, (D), (N), (P), (WA) and nothing
else.
```

After:

```latex
This section proves the count of relative norms that the rest of this part uses. The
proof is modelled on \cite[Section~7]{QR}, with the cone of totally positive elements
replaced by a compact
group that remembers signs and arguments, and with local conditions at finite places.
It uses (H) for $F$ and for class characters of $K$, (D), (N), (P), (WA) and nothing
else; in particular it uses no statement of \cite{QR} or of \cite{DSCM}.

For CM fields Theorem~\ref{thm:EQ} contains \cite[Inputs~2.1 and 2.2]{DSCM}. The theorem
is stated for balanced radii and the inputs for boxes of every shape, so we say how one
passes from one to the other. Let $K$ be a CM field. For the cell $\cD=\prod_\rho(0,1]$
the condition $t_R(\nu)\in\cD$ says that $\nu$ lies in the box with sides $X_\rho(R)$.
The theorem with $\Omega=\hnM$ is the first input for balanced radii
\textup{(}$\covol(\fn_0)=\sqrt{|d_F|}\,N\fa$\textup{)}, and dividing the count for $\Omega$
by the count for $\hnM$ gives the second input for balanced radii. For arbitrary radii
$R$ choose a unit $\epsilon\in\cO_K^\times$ with $R=\epsilon R'$ and $R'$ balanced
(Section~\ref{sub:units}). Multiplication by $N(\epsilon)$ maps $\cN_\fa$ onto itself, the
box with sides $X_\rho(R')$ onto the box with sides $X_\rho(R)$, and $\Omega$ onto
$N(\epsilon)\Omega$. The set $N(\epsilon)\Omega$ is compact and open, and
$\sn_M(N(\epsilon)\Omega)=\sn_M(\Omega)$, because at every $v\mid M$ multiplication by the
unit $N(\epsilon)$ preserves the Haar measure of $\fn_{0,v}$ and the set $N(\fa_v)$. A
compact open set $\Omega$ is a finite union of cosets of $M^j\hnM$ for some $j\ge1$, so
$N(\epsilon)\Omega$ depends only on the class of $N(\epsilon)$ modulo $M^j$, and only finitely
many sets $N(\epsilon)\Omega$ occur. Applying the theorem to each of them gives both inputs
uniformly in the shape of the box.
```

## nc-12. "Theorem NC-A of the notes"

Before:

```latex
For $M=1$ and $\cD=\prod_\rho(0,c]\times\dots$ a signed box this is Theorem NC-A of the
notes \cite[Theorem~12.5]{QR}. Since $t_R(\nu)\in\cD$ means $\nu\in X\cD$ with
```

After:

```latex
For $M=1$ and $\cD=\prod_\rho(0,c]\times\dots$ a signed box this is
\cite[Theorem~12.5]{QR}. Since $t_R(\nu)\in\cD$ means $\nu\in X\cD$ with
```

## nc-13. Reference to the audit removed

Before:

```latex
instance has $(e,l,s)=(2,1,0)$. (This is fix~2 of the audit
\texttt{journal/R-phase12-nc-audit.md}.)
```

After:

```latex
instance has $(e,l,s)=(2,1,0)$.
```

## nc-14. Remark with numerical checks at the end of Section nc:sec:EQ: audits removed

Before:

```latex
\begin{remark}[Numerical checks from the audit]
The audit \texttt{journal/R-phase12-nc-audit.md} counted norms in signed boxes for four
fields with signatures $(1,1,0)$ and $(2,1,0)$, $r\in\{0,1,2\}$, up to $x=2^{27}$, by
Hasse's local test. Normalised by $x$ and $\sqrt{\log x}$ the counts are $5$ to $7\%$
above the limit and decrease like $1/\log x$; normalised by the number $n$ of points of
the box set and $\sqrt{\log n}$, as in the notes, the same data read $3\%$ below (this
is fix~3 of the audit). The counts for the two signs at the Lorentzian place agree to
```

After:

```latex
\begin{remark}[Numerical checks]
We counted norms in signed boxes for four
fields with signatures $(1,1,0)$ and $(2,1,0)$, $r\in\{0,1,2\}$, up to $x=2^{27}$, by
Hasse's local test. Normalised by $x$ and $\sqrt{\log x}$ the counts are $5$ to $7\%$
above the limit and decrease like $1/\log x$; normalised by the number $n$ of points of
the box set and $\sqrt{\log n}$, the same data read $3\%$ below. The counts for the two signs at the Lorentzian place agree to
```

## nc-15. Same remark: "The audit of this paper found"

Before:

```latex
the density $1/\sqrt{\log|\mathrm N\nu|}$ is larger). The audit of this paper
(\texttt{journal/R-phase14-nc-paper-audit-A.md}, Section~4) found differences of $3.5\%$
```

After:

```latex
the density $1/\sqrt{\log|\mathrm N\nu|}$ is larger). A further computation found differences of $3.5\%$
```

## nc-16. Bare number of [DSCM] made a citation (Lemma 4.3)

Before:

```latex
\emph{0. The block sieve.} \cite[Lemmas~4.1, 4.2, 4.3]{DSCM} are combinatorial. Lemma~4.3
```

After:

```latex
\emph{0. The block sieve.} \cite[Lemmas~4.1, 4.2, 4.3]{DSCM} are combinatorial. \cite[Lemma~4.3]{DSCM}
```

## nc-17. "the form of this paper"

Before:

```latex
there. The dual basis is now taken for the form $\ip\cdot\cdot$ of this paper, which
```

After:

```latex
there. The dual basis is now taken for the form $\ip\cdot\cdot$ of this part, which
```

## nc-18. Bare numbers of [DSCM] made citations (Lemmas 4.6, 4.7)

Before:

```latex
$\fc\fa$ is $\fc^{-1}\fa^*$, without conjugation. So: in Lemma~4.6 read
$\dist(\phi,\fc^{-1}\fa^*)$; in the proof of Lemma~4.7 the points $t_\fc$ lie in
```

After:

```latex
$\fc\fa$ is $\fc^{-1}\fa^*$, without conjugation. So: in \cite[Lemma~4.6]{DSCM} read
$\dist(\phi,\fc^{-1}\fa^*)$; in the proof of \cite[Lemma~4.7]{DSCM} the points $t_\fc$ lie in
```

## nc-19. Bare number of [DSCM] made a citation (Input 2.1)

Before:

```latex
$x/\sqrt{\log x}$ into the count of norms by Input~2.1, is not needed.)
```

After:

```latex
$x/\sqrt{\log x}$ into the count of norms by \cite[Input~2.1]{DSCM}, is not needed.)
```

## nc-20. Two-set theorem: reference to the note and its audit removed

Before:

```latex
Part (a) is quoted. Parts (b) and (c) are Theorems~15.1 and 15.2 of the note on the
two-set constants named in Section~\ref{sub:status}; the proofs below follow that note
and its audit. In both proofs the image set is unchanged when $W$ and $W'$ are exchanged,
```

After:

```latex
Part (a) is quoted. Parts (b) and (c) are proved below. In both proofs the image set is unchanged when $W$ and $W'$ are exchanged,
```

## nc-21. Remark, item (4) about an earlier version: deleted

Before:

```latex
measure $4^e2^l\pi^s$, and $\vol\mathsf D=\pi^e2^l(\pi^2/6)^s$.
(4) An earlier version of this paper contained a proof, due to the referee of
Sections 6 to 12, that the diamond is optimal in Theorem~\ref{lem:twoset}(b) among
convex centrally symmetric sets $W=W'$. That statement is now a special case of the
theorem and the proof was removed.
\end{remark}
```

After:

```latex
measure $4^e2^l\pi^s$, and $\vol\mathsf D=\pi^e2^l(\pi^2/6)^s$.
\end{remark}
```

## nc-22. Dedekind's discriminant theorem: "quoted from memory" in neutral wording

Before:

```latex
prime does (Dedekind's discriminant theorem, a classical fact that is also quoted
from memory), so $N\fd=\prod_{\fp\in\Ram}N\fd_\fp$; the
```

After:

```latex
prime does (Dedekind's discriminant theorem, a classical fact that is also quoted
without a check at a source), so $N\fd=\prod_{\fp\in\Ram}N\fd_\fp$; the
```

## nc-23. "the constant of the notes, which is what was audited"

Before:

```latex
(We keep the constant $0.15925$ of the notes, which is what was audited; any constant up
to $0.1653$ is proved.) Finally $36\cdot0.15925=5.733>1$, $l\ge1$ and $e\ge1$, so
```

After:

```latex
(Any constant up
to $0.1653$ is proved; we keep $0.15925$.) Finally $36\cdot0.15925=5.733>1$, $l\ge1$ and $e\ge1$, so
```

## nc-24. Remark nc:rem:l1: "the notes of Remark", pointer to the journal

Before:

```latex
For $m_K$ itself it gives $m_K\ge0.973$ only when $e\ge2.068\,s+2.20$; the notes of
Remark~\ref{rem:routes} were written to cover the other signatures and are not needed
once the constant is $\kappa_K$. (2) Theorem~\ref{thm:packing} can be used for $l\ge1$
```

After:

```latex
For $m_K$ itself it gives $m_K\ge0.973$ only when $e\ge2.068\,s+2.20$; the routes of
Remark~\ref{rem:routes} address the other signatures and are not needed
once the constant is $\kappa_K$. (2) Theorem~\ref{thm:packing} can be used for $l\ge1$
```

## nc-25. Remark nc:rem:l1: pointer to the journal

Before:

```latex
less than $0.94673$ (a computed table in the note
\texttt{journal/N-phase16-last-signatures.md}, not a proof). This is why the two cases
```

After:

```latex
less than $0.94673$ (a computed table, not a proof). This is why the two cases
```

## nc-26. Section "Notes for a referee": the subsection "Where to look first" and the paragraph on the fixes requested by the audit are deleted; the numerical checks are kept as a section

Before:

```latex
\section{Notes for a referee}\label{sec:referee}

\subsection{Where to look first}\label{sub:referee}

\begin{enumerate}[leftmargin=2em,itemsep=3pt]
\item \emph{Section~\ref{sec:EQ} \textup{(}Theorem~\ref{thm:EQ}\textup{)}.} It is new,
long, and was read by its two writers and then by the referee of Sections 1 to 5, who
checked the points below and found them correct. Points to check:
(a) Lemma~\ref{lem:char}(ii): that a character of ideals which agrees on principal
ideals with (local character)$\times$(character at infinity) is a Gr\"ossencharacter in
the sense of (H), and the argument by weak approximation that it is of the form $N^{it}$
only in the trivial case;
(b) the list of exceptional pairs $(\psi,\omega)$ in the proof of
Lemma~\ref{lem:weak}(i), in particular the case $r=0$, where the character $\sgn_E$
produces the factor $1+\sgn_E$;
(c) Step~4 of Proposition~\ref{prop:onecell}: the two families of pairs $(\phi,J)$ and
the identity $2^{-r}2^{1[r\ge1]}(1+1[r=0])=2^{1-r}$;
(d) Lemma~\ref{lem:G0}(b): the function $G_{h_0}$ is discontinuous only on a null set,
for cells with polar rectangles at complex places;
(e) Lemma~\ref{lem:integral}: the passage from norms of elements of $K$ to norms of
elements of $\fa$;
(f) Step~3 of the proof of Theorem~\ref{thm:EQ}: uniformity over balanced radii by
monotonicity in the cell.
The statement was tested numerically in one field with a complex place and with local
conditions (Section~\ref{sub:numerics}).
\item \emph{Theorem~\ref{thm:E}, Steps 1 to 3.} The orbit count \eqref{eq:Lprime} and
the claim that $L'$ does not depend on the window; the count of pairs $(m,\nu_2)$ by
\eqref{eq:C4}; the box-intersection step and the bounds \eqref{eq:Ybounds}; the passage
$\theta b\in\fM_\fa(Q_1,\sK_1;Y^{x,x'})\Rightarrow\theta\in\fM_\fa(Q,\sK;R)$; the order of
the choices in Step~5.
\item \emph{Lemma~\ref{lem:R}.} The proof is a list of changes to
\cite[Section~4]{DSCM}. The list was written in the first sitting; in the second
sitting items 2, 5 and 7 were rechecked (the inequality $|y|^2\ge g(N\fb)^{1/g}$, the
dual basis for the indefinite pairing, the interval factor), but the proof of
\cite[Lemma~4.7]{DSCM} was not reread line by line against item~3. The referee of
Sections 1 to 5 has since done this, for \cite[Lemmas~4.1 to 4.8]{DSCM}, and found the
transfer correct (\texttt{journal/R-phase14-nc-paper-audit-A.md}, Section~3).
\item \emph{Proposition~\ref{prop:F}, Steps 1, 3, 4, 6.} The normalisation
\eqref{eq:unfold} (covolume $1$); that $\psi'$ is a Gr\"ossencharacter modulo $M$ whose
infinity type is not of finite order at the places that are not Euclidean, so that (H)
is needed in its general form; compactness of $\{h_{\mathsf x}:\mathsf x\in Z_0\}$ in
$C(\Gamma_{\rm nc})$; the choice of reduced $d_\pi$; the identification of
$\int_{\Gamma_{\rm nc}}h_{\mathsf x_\pi}$ with an integral against $\sigma_{\infty,t}$.
\item \emph{Proposition~\ref{prop:limit}, Steps 2 and 3.} That $c_0$ and $\eta_0$ are
chosen from $F$ alone, before $\eps$; that both $H$ and $H_k$ vanish outside
$\sB_3\times\ha$, which is needed for Lemma~\ref{lem:red}, for
Lemma~\ref{lem:fibreprops}(b) and for Proposition~\ref{prop:F}; that $V^\circ_k$ is open
and bounded in $\FR^\circ\times\hnM$, as Lemma~\ref{lem:T} requires.
\item \emph{Theorem~\ref{lem:twoset}\textup{(b)}, \textup{(c)} and
Theorem~\ref{thm:NKinf}.} The text of Section~\ref{sub:twoset} is new and unread. Points
to check in (c): the two uses of (BM), for the sections and for the level sets
$A_t$, $B_u$; that \eqref{eq:cx3} follows from \eqref{eq:cx1} for all points of $G_a$ and
$G_b$, not only for boundary points; the weight $4q^3$ in \eqref{eq:cx4}; the step from
\eqref{eq:cx3} to \eqref{eq:cx5} through Lemma~\ref{lem:line}(ii); that $E_q\ne\emptyset$
for all $q<q_a$; the integration by parts and the antiderivative in Step~6; the algebra
that leads to $(x\cosh x-\sinh x)/(2\sinh^3x\cosh2x)$; Lemma~\ref{lem:hyp}. In (b): the
pairing $u(t)$ and the integral in Step~3. In Theorem~\ref{thm:NKinf} the two-set
inequality is used once for each place, for two compact sections with Lebesgue measure,
in the form with the minimum; the induction stays inside the class of sets of level $M$
with compact windows. The auditor of the note checked that the constant enters the
first version of this paper only there, in Proposition~\ref{prop:N} and in the last
display of Section~\ref{sec:proof}.
\item \emph{Citations into \cite{DSCM}} at Lemma~\ref{lem:fibre}(c),
Lemma~\ref{lem:reduced}(a), Lemma~\ref{lem:R}, Lemma~\ref{lem:X},
Theorem~\ref{thm:NKinf}, Lemma~\ref{lem:fibreprops}, Propositions~\ref{prop:N},
\ref{prop:F} (Steps 2, 3, 5, 7) and \ref{prop:limit} (Steps 0, 1). Each says what is
substituted. Numbers of statements and equations of \cite{DSCM}, \cite{DS} and \cite{QR}
were checked against compiled copies of the versions of 19 December 2026.
\item \emph{The cited theorems.} (H) is used for characters with arbitrary infinity
type, including the non-vanishing on $\re s=1$; (D) is used with exponents $\frac12$
and $\frac12-(1-z)\kappa_\gamma$ and in the form with an additional holomorphic term.
Both are quoted from memory, by the writers and by the referees, and are still to be
checked at a source, together with (N) and (BM).
\item \emph{Section~\ref{sec:kappa}, the arithmetic.} The text is new and unread.
Points to check: Lemma~\ref{lem:reg}(b), the column operations and the two blocks (the
note proves the same formula by an orthogonal decomposition of logarithmic lattices;
the auditors confirmed the formula numerically on several thousand fields);
Lemma~\ref{lem:chev}, the bookkeeping of the indices; the powers of $2$ and $\pi$ in the
proof of Proposition~\ref{prop:23}; the values $\xi(1)$ and $\xi(2)$ in
Lemma~\ref{lem:residue}; in Lemma~\ref{lem:avoid}, that a complex place enters $\Phi$ with
the first power of $2\cosh a-2\cos\varphi$ and the norm with the second; in
Theorem~\ref{thm:packing}, the measure of $V$ and the bound for the complex factor on
the disc of radius $2b'$ (the proof here uses a power series and differs from the
note, which maximises on circles); the constants $1.2158$, $3.0808$, $1.533$ of
Theorem~\ref{thm:l0} and $0.1344$, $2.4317$, $0.15925$ of Theorem~\ref{thm:l1}. All
numerical constants in Section~\ref{sec:kappa} were recomputed by the editor with $30$
digits and are rounded in the safe direction.
\item \emph{The classical inputs of Section~\ref{sec:kappa}.} (Ch) must be checked at a
source in exactly the form stated: ordinary class groups, the product of ramification
indices over all places with the real places that become complex counted, and the unit
index $[\cO_F^\times:\cO_F^\times\cap N(K^\times)]$. An error by a factor $2$ there would
change \eqref{eq:23} by that factor. The numerical tests of the audits support the form
used: the inequality of Lemma~\ref{lem:chev} was found to hold with equality in fields
of every signature tested, and \eqref{eq:23} to hold within $1\%$ of equality. The
referee of this section has since verified (Ch) itself, in the form stated, by counting
the classes fixed by $\tau$ in $11\,624$ fields (Section~\ref{sub:numerics}); this is
evidence for the form of the statement, not a substitute for a source. ($\Xi$)
is a standard consequence of the Hadamard product; the normalisation at complex places
is discussed where it is stated. If the true formula were smaller by a factor $2$, the bounds
$1.307$ and $1.533$ would become $0.653$ and $0.766$, below $0.94673$; so the corollary
does depend on the exact form.
\end{enumerate}

\paragraph{The fixes requested by the audit of the notes.} The audit of the notes on
which this paper is based (Section~8 of the file
\texttt{journal/R-phase12-nc-audit.md}) asked for four changes. (1) The statement attributed to Hall and Tenenbaum
(Theorem~01 of their book \emph{Divisors}) was misquoted in the notes; it was used there
for Proposition~R and the count of distances of full box sets. \emph{This paper does not
use that theorem}: the formula for $D(M(\fa,R))$ in Proposition~\ref{prop:D} is derived
from Proposition~\ref{prop:limit} and Theorem~\ref{thm:EQ}. (2) ``$r=0$ forces $e$ even''
and the remaining sign characters: Lemma~\ref{lem:hasse}(c) and the remark after it.
(3) The normalisation of the numerical data: stated in the remark at the end of
Section~\ref{sec:EQ}. (4) The exponent $e+l+s-1$: \eqref{eq:cosetcount} and the remark
after Lemma~\ref{lem:G0}.

\subsection{Numerical sanity checks}\label{sub:numerics}
```

After:

```latex
\section{Numerical checks}\label{sub:numerics}
```

## nc-27. Numerical checks: "the fields of the audit"

Before:

```latex
decreases roughly like $1/\log x$, as for the fields of the audit.
```

After:

```latex
decreases roughly like $1/\log x$, as for the fields of the remark at the end of
Section~\ref{sec:EQ}.
```

## nc-28. Numerical checks: "The referee of Sections 6 to 12 computed", pointer to the journal

Before:

```latex
\paragraph{Distances of subsets: an attempt to break the lower bound.} The referee of
Sections 6 to 12 computed $D(S)$ exactly for subsets of box sets of the quartic field of
discriminant $-507$ ($e=l=1$, $m_K=1.378$; scripts and logs in
\texttt{code/R/phase14b/}, \texttt{nc\_subsets.py}, \texttt{run\_R15.log}; the table is
taken from Section~4 of \texttt{journal/R-phase14-nc-paper-audit-B.md}). Let
```

After:

```latex
\paragraph{Distances of subsets: an attempt to break the lower bound.} We
computed $D(S)$ exactly for subsets of box sets of the quartic field of
discriminant $-507$ ($e=l=1$, $m_K=1.378$; scripts and logs in
\texttt{code/R/phase14b/}, \texttt{nc\_subsets.py}, \texttt{run\_R15.log}). Let
```

## nc-29. Numerical checks: history of the computation, "The referee also solved"

Before:

```latex
diamond, whose limit is $\kappa_K=2m_K$. This is what Theorem~\ref{thm:main} now
asserts; when the computation was made, only the lower bound $m_K$ was proved and a
violation would have needed a ratio tending to less than $\frac12$. The referee also
solved, on grids of $60$, $120$ and $240$ cells, the linear programme for the best
```

After:

```latex
diamond, whose limit is $\kappa_K=2m_K$. This is what Theorem~\ref{thm:main}
asserts. We also
solved, on grids of $60$, $120$ and $240$ cells, the linear programme for the best
```

## nc-30. Numerical checks: "The auditor of the note on" (two-set inequalities)

Before:

```latex
\paragraph{The two-set inequalities.} The auditor of the note on
Theorem~\ref{lem:twoset}(b), (c) searched for counterexamples (scripts and logs in
\texttt{code/R/phase16/}; the numbers are from Section~3 of
\texttt{journal/R-phase16-two-set-audit.md}). In $\R^2$: an optimiser over pairs of
```

After:

```latex
\paragraph{The two-set inequalities.} We searched for counterexamples to
Theorem~\ref{lem:twoset}(b), (c) (scripts and logs in
\texttt{code/R/phase16/}). In $\R^2$: an optimiser over pairs of
```

## nc-31. Numerical checks: "The auditor of the note on" (lower bound)

Before:

```latex
\paragraph{The lower bound for $\kappa_K$.} The auditor of the note on
Section~\ref{sec:kappa} computed, in PARI, for $1347$ fields $K=F(\sqrt d)$ with $l=0$
or $l=1$, of degree up to $24$ and with $w_K$ up to $30$ (scripts and logs in
\texttt{code/R/phase17/}; Section~3 of \texttt{journal/R-phase17-packing-audit.md}):
```

After:

```latex
\paragraph{The lower bound for $\kappa_K$.} We computed, in PARI, for $1347$ fields $K=F(\sqrt d)$ with $l=0$
or $l=1$, of degree up to $24$ and with $w_K$ up to $30$ (scripts and logs in
\texttt{code/R/phase17/}):
```

## nc-32. Numerical checks: "in the earlier audit"

Before:

```latex
$(F,q)$ of degree $4$ to $12$ in the earlier audit
\texttt{journal/R-phase10-non-cm-audit.md}.
```

After:

```latex
$(F,q)$ of degree $4$ to $12$ in an earlier computation.
```

## nc-33. Numerical checks: "The referee of Sections ... of the present text computed"

Before:

```latex
\paragraph{Chevalley's formula and the lower bound, a second search.} The referee of
Sections~\ref{sub:twoset} and \ref{sec:kappa} of the present text computed, in PARI, for
```

After:

```latex
\paragraph{Chevalley's formula and the lower bound, a second search.} We computed, in PARI, for
```

## nc-34. Numerical checks: "the counts of the audit"

Before:

```latex
\paragraph{Earlier checks.} See the remark at the end of Section~\ref{sec:EQ} for the
counts of the audit (signatures $(1,1,0)$ and $(2,1,0)$, $r=0,1,2$, both signs).
```

After:

```latex
\paragraph{Further checks.} See the remark at the end of Section~\ref{sec:EQ} for
counts of norms in signed boxes (signatures $(1,1,0)$ and $(2,1,0)$, $r=0,1,2$, both signs).
```

## nc-35. Referee report ("Which result is needed?"): the theorem includes CM fields, and its proof does not use the inputs of Part III or any theorem of Part I

Before:

```latex
For CM fields the full model set has $D(M)\sim c_K\,n/\sqrt{\log n}$, so the full model
set is extremal there.
```

After:

```latex
The theorem includes the CM fields ($l=s=0$). For a CM field it is
\cite[Theorem~1.1]{DSCM}: there the lower bound for $|S|$ is written with the same
quantity, the volume of the window divided by the covolume of $\fa$. The proof given in
this part does not use \cite[Inputs~2.1 and 2.2]{DSCM}, and it uses neither
\cite[Theorem~1.1]{DSCM} nor \cite[Corollary~1.2]{DSCM}. The count of relative norms that
it needs is Theorem~\ref{thm:EQ}, which is proved in Section~\ref{sec:EQ} from the
classical theorems alone. The statements of \cite{DSCM} that are cited
(Section~\ref{sub:status} lists them) are lemmas whose proofs do not use the two inputs;
where a proof in \cite{DSCM} does use the asymptotic count of norms, the step is replaced
here (Lemma~\ref{lem:count}, the last line of the proof of Lemma~\ref{lem:X}, Step~7 of
the proof of Proposition~\ref{prop:F}). From \cite{QR} this part takes the definitions of
$m_K$ and of $\mathrm{MS}^*$ and no theorem. So for a CM field the present part proves
\cite[Theorem~1.1]{DSCM} without the theorems of \cite{QR} on norms in boxes.

For CM fields the full model set has $D(M)\sim c_K\,n/\sqrt{\log n}$, so the full model
set is extremal there.
```

## nc-36. Referee report (rational Mertens estimate): the full form is restated, since the choice of $w_0$ in the block sieve of Part III needs the limit $\log2$ of the block sums

Before:

```latex
$y\ge3$; and \textbf{(M$_\Q$)}: $\sum_{p\le y}1/p=\log\log y+O(1)$,
$\prod_{p\le y}(1-1/p)\ge c/\log y$.
```

After:

```latex
$y\ge3$; and \textbf{(M$_\Q$)}: $\sum_{p\le y}1/p=\log\log y+B+O(1/\log y)$ with a constant
$B$, and
$\prod_{p\le y}(1-1/p)\ge c/\log y$, for $y\ge2$. This is the form stated in
\cite[Section~2.2]{DSCM}. The remainder $O(1/\log y)$ is needed, and a remainder $O(1)$
would not be enough: the block sieve \cite[Lemmas~4.1 to 4.3]{DSCM}, which is used in
Section~\ref{sec:sieve}, chooses its constant $w_0$ so that
$\sum_{w\le p\le w^2}1/p+6/\sqrt w\le1$ for all $w\ge w_0$, and this is possible because
the sum tends to $\log2<1$ as $w\to\infty$.
```

## nc-37. Referee report (measure correction in Step 1 of the proof of Proposition nc:prop:F): the Haar probability measure of the quotient is the image of the restriction of $\gamma^+$ to a fundamental domain; identity (nc:eq:unfold) is unchanged

Before:

```latex
$\mathsf D$ a fundamental domain of $U^1$ in $K^1_\R$, so it has $\gamma^+$-measure $1$:
the Haar probability measure of $\Gamma_{\rm nc}$ is the image of $\gamma^+$, and for
every continuous function $h$ on $\Gamma^+$ of the form
```

After:

```latex
$\mathsf D$ a measurable fundamental domain of $U^1$ in $K^1_\R$, so it has
$\gamma^+$-measure $1$. The Haar probability measure of $\Gamma_{\rm nc}$ is the image,
under the quotient map, of the restriction of $\gamma^+$ to $\mathsf D\times\Gamma_f$:
this image has mass $1$, and it is invariant because $\gamma^+$ is invariant and every
translate of $\mathsf D\times\Gamma_f$ is again a fundamental domain. (The image of
$\gamma^+$ itself is not a probability measure; it has infinite mass when $k\ge1$.) The
translates $(\mathsf D\times\Gamma_f)\kappa(u)$, $u\in U^1$, are disjoint and cover
$\Gamma^+$. Summing the integrals of $h_0$ over these translates we get, for
every continuous function $h$ on $\Gamma^+$ of the form
```

## nc-38. Referee report, page 9, item 1: the question of Remark nc:rem:twoset(4) is answered; the geometric-mean form is stated as Proposition nc:prop:geomean with the proof of the report, which was checked against Step 3 of the proof of (b), (nc:eq:cx7), the value of $I(\kappa)$ and Lemma nc:lem:hyp

Before:

```latex
(4) The inequalities are proved with $\min(|W|,|W'|)$, which is the form that
Theorem~\ref{thm:NKinf} needs. We do not know whether they hold with
$\sqrt{|W|\,|W'|}$; the proofs above do not give this.
\end{remark}
```

After:

```latex
(4) The inequalities are stated with $\min(|W|,|W'|)$, which is the form that
Theorem~\ref{thm:NKinf} needs. They also hold with $\sqrt{|W|\,|W'|}$; see
Proposition~\ref{prop:geomean}.
\end{remark}

\begin{proposition}[Geometric mean form]\label{prop:geomean}
Let $W,W'$ be nonempty compact sets as in Theorem~\ref{lem:twoset}. Then
\begin{enumerate}[label=\textup{(\alph*)}]
\item if $W,W'\subset\C$, then
$\Leb\{|w-w'|^2:\ w\in W,\ w'\in W'\}\ge\frac4\pi\sqrt{|W|\,|W'|}$;
\item if $W,W'\subset\R^2$, then
$\Leb\{(x-x')(y-y'):\ (x,y)\in W,\ (x',y')\in W'\}\ge\sqrt{|W|\,|W'|}$;
\item if $W,W'\subset\C^2$, then the planar measure of
$\{(z_1-z'_1)(z_2-z'_2):\ z\in W,\ z'\in W'\}$ is at least $\frac6\pi\sqrt{|W|\,|W'|}$.
\end{enumerate}
The constants are best possible, by the examples of Theorem~\ref{lem:twoset}, in which
$W=W'$.
\end{proposition}

Parts (b) and (c) are due to the referee report \cite{chatgpt-report}, which observed that the proofs of
Theorem~\ref{lem:twoset}(b), (c) give them if the weighted sum of the two measures is
kept until the last step. Since $\min(|W|,|W'|)\le\sqrt{|W|\,|W'|}$, the proposition
contains Theorem~\ref{lem:twoset}. It concerns the local inequalities only: a theorem on
the distances between two different dense subsets of a box set would need its own
transfer argument, which we do not give.

\begin{proof}
We may assume $|W|>0$ and $|W'|>0$, and we write $A=|W|$, $B=|W'|$. Both sides of each
inequality are unchanged when $W$ and $W'$ are exchanged.

(a) By \cite[Lemma~3.7]{DS} the measure is at least
$\frac1\pi(\sqrt A+\sqrt B)^2\ge\frac4\pi\sqrt{AB}$.

(b) We use the notation of the proof of Theorem~\ref{lem:twoset}(b), with $h_a\le h_b$
and $\lambda=h_a/h_b$. Step~3 of that proof gives $A+\lambda B\le2M$ if $\lambda=1$, and
\[
   A+\lambda B\ \le\ 2M\,\frac{\lambda x}{1-\lambda}\qquad(\lambda=e^{-x}<1,\ x>0).
\]
By the inequality of arithmetic and geometric means, $A+\lambda B\ge2\sqrt{\lambda AB}$. For
$\lambda=1$ this gives $\sqrt{AB}\le M$. For $\lambda<1$ it gives
\[
   \sqrt{AB}\ \le\ M\,\frac{x\sqrt\lambda}{1-\lambda}=M\,\frac{x}{e^{x/2}-e^{-x/2}}
   =M\,\frac{x/2}{\sinh(x/2)}\ <\ M
\]
by Lemma~\ref{lem:hyp}.

(c) We use the notation of the proof of Theorem~\ref{lem:twoset}(c), with $q_b\le q_a$,
$\kappa=q_b/q_a$ and $c^2=\pi M$. By \eqref{eq:cx7}, $A+\kappa^{-4}B\le c^2I(\kappa)$, and
$A+\kappa^{-4}B\ge2\kappa^{-2}\sqrt{AB}$. For $\kappa=1$ we have $I(1)=\frac13$, so
$2\sqrt{AB}\le\pi M/3$. For $\kappa=e^{-x}<1$ the value of $I(\kappa)$ found in Step~6 gives
\[
   2e^{2x}\sqrt{AB}\ \le\ \pi M\,\frac{e^{2x}(x\cosh x-\sinh x)}{\sinh^3x},\qquad
   \sqrt{AB}\ \le\ \frac{\pi M}2\cdot\frac{x\cosh x-\sinh x}{\sinh^3x}\ <\ \frac{\pi M}6
\]
by Lemma~\ref{lem:hyp}. In both cases $M\ge\frac6\pi\sqrt{AB}$.
\end{proof}
```

## nc-39. Open problems of the introduction: the geometric-mean form is no longer open (Proposition nc:prop:geomean)

Before:

```latex
Theorem~\ref{lem:twoset}(b), (c), and the form of these inequalities with
$\sqrt{|W|\,|W'|}$ in place of $\min(|W|,|W'|)$ (Remark~\ref{rem:sharp}); the true
```

After:

```latex
Theorem~\ref{lem:twoset}(b), (c), and in Proposition~\ref{prop:geomean}
(Remark~\ref{rem:sharp}); the true
```

## nc-40. Numerical checks: "this form is not proved" replaced by the reference to Proposition nc:prop:geomean

Before:

```latex
optimiser found no ratio below $1.0078$ in $\R^2$; this form is not proved.
```

After:

```latex
optimiser found no ratio below $1.0078$ in $\R^2$, in agreement with
Proposition~\ref{prop:geomean}(b).
```

## nc-41. Referee report, numerical precision: $0.9730^2=0.946729$ exactly; $0.94673$ is an upper bound for it

Before:

```latex
The number to beat is $0.9730^2=0.94673$ (Corollary~\ref{cor:MSstar} and the paragraph
```

After:

```latex
The number to beat is $0.9730^2=0.946729<0.94673$ (Corollary~\ref{cor:MSstar} and the paragraph
```

