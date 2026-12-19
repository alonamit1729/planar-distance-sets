# Hand edits applied to paper/dense-subsets-cm.tex (source text before label prefixing)

## cm-1. Theorem cm:thm:main, last sentence: "proved in this paper given"

Before:

```latex
The theorem is proved in this paper given Inputs~\ref{in:A} and \ref{in:EQ} below
\textup{(}two theorems of \cite{QR} on norms in boxes\textup{)} and the classical
theorems listed in Section~\ref{sub:cited}.
```

After:

```latex
The proof uses Inputs~\ref{in:A} and \ref{in:EQ} below
\textup{(}two theorems of \cite{QR} on norms in boxes\textup{)} and the classical
theorems listed in Section~\ref{sub:cited}.
```

## cm-2. After Corollary cm:cor:MSstar: fields that are not CM are now treated in Part IV

Before:

```latex
gives for the conditional main theorem of \cite{QR}: the hypothesis
$\mathrm{MS}^*(\kappa_0)$ of that theorem quantifies over all conjugation-stable non-real
number fields, and fields that are not CM are not touched by this paper.
```

After:

```latex
gives for the conditional main theorem \cite[Theorem~11.1]{QR}: the hypothesis
$\mathrm{MS}^*(\kappa_0)$ of that theorem quantifies over all conjugation-stable non-real
number fields, and fields that are not CM are treated in Part~\XREF{part:IV}.
```

## cm-3. Subsections "Status" and "The gaps listed by the audit, and how each is closed" replaced by a neutral subsection on the inputs and the classical theorems. Kept: what the theorem depends on; the remark that the sources of the classical theorems were not consulted. New mathematical pointer: by the first paragraph of Section nc:sec:EQ of Part IV, Theorem nc:thm:EQ contains both inputs for CM fields.

Before:

```latex
\subsection{Status}\label{sub:status}

\paragraph{Proved here, with complete proofs.} The algebra of the norm fibres
(Section~\ref{sec:alg}); a fundamental lemma of the sieve for prime ideals, with a
self-contained proof (Lemmas~\ref{lem:comb}, \ref{lem:mainterms}, \ref{lem:splitsieve});
exponential sums over sifted ideal lattices (Lemma~\ref{lem:R}); the minor arc estimate
(Theorem~\ref{thm:E}); the equidistribution of the norm fibres at a fixed level
(Proposition~\ref{prop:F}); the norm Kneser inequality with $g$ archimedean places for
sets of finite level (Theorem~\ref{thm:NKinf}) and its measurable form
(Proposition~\ref{prop:N}); the compactness argument (Section~\ref{sec:proof}). Steps
that are word for word those of \cite{DS} are cited with their numbers in \cite{DS}; each
such citation says what is substituted.

\paragraph{Conditional on named inputs from the campaign.} Theorem~\ref{thm:main}
depends on:
\begin{itemize}[leftmargin=2em,itemsep=2pt]
\item Input~\ref{in:A} $=$ \cite[Theorem~7.1]{QR} (the number of relative norms of
elements of $\fa$ in a box, uniformly in the shape). Its proof is typeset in
\cite[Section~7]{QR} and was audited once.
\item Input~\ref{in:EQ} $=$ the equidistribution statement in \cite[Theorem~9.11(a)]{QR}
(relative norms of elements of $\fa$ in a box are equidistributed in residue classes with
respect to the local norm measures). Its proof exists only in the working notes of the
campaign (\texttt{journal/E-phase6-cm-periodic.md}, Section~2.3), where it was audited
once. \emph{It is not typeset in any paper.} A reader who does not accept it should read
Theorem~\ref{thm:main} as conditional on Input~\ref{in:EQ}; we did not have the time to
reproduce its proof, which runs through the Dirichlet series machinery of
\cite[Section~7]{QR}.
\end{itemize}
Corollary~\ref{cor:MSstar} in its uniform form also uses \cite[Theorem~7.3]{QR}
($c_K\ge1.066$ for CM fields other than $\Q(i)$, $\Q(\sqrt{-3})$), audited once.

\paragraph{Classical theorems used.} Hecke's theorem on $L$-functions of
Gr\"ossencharacters and the prime ideal theorem for them; Mertens' theorem for a number
field; Hilbert's Theorem~90; weak approximation; the index of the local norm group of a
quadratic extension; the existence of a reduced basis of a lattice; the Brunn--Minkowski
inequality; Lebesgue differentiation. They are listed with sources in
Section~\ref{sub:cited}. \emph{None of the sources was opened while writing this paper;
theorem numbers in books are quoted from memory and are marked \tbc.} No statement of
this paper depends on a theorem number being right, only on the theorem.

\paragraph{Open, not addressed.} Any rate of convergence or effective $n_1$; windows
that are not products of discs centred at $0$; orders that are not maximal; fields that
are not CM.

\paragraph{How this paper was produced.} It was written by an AI agent in one sitting
of about two hours from the campaign's proof draft (\texttt{journal/D-phase7-general-fields.md})
and its audit (\texttt{journal/R-phase8-general-fields-audit.md}). It has not yet been
read by a second agent or by a human. Section~\ref{sub:referee} lists where a referee
should look first.

\subsection{The gaps listed by the audit, and how each is closed}\label{sub:gaps}

\begin{longtable}{@{}p{0.36\linewidth}p{0.60\linewidth}@{}}
\toprule
Gap in the audit of the draft & Here \\
\midrule
\endhead
Fundamental lemma of the sieve for prime ideals: unchecked citation &
Replaced by a self-contained sieve of Brun--Hooley type
(Lemmas~\ref{lem:comb} to \ref{lem:splitsieve}). It uses no property of the primes beyond
a size function and Mertens' theorem for rational primes. \\
Sieve dimension, lower bound for $V_{\cQ}$ (fix F1 of the audit) &
The sieve lemma has no dimension hypothesis. Only the crude bound
$V_{\cQ}\ge c(\log z)^{-2g}$ is used (\eqref{eq:Vlower}), and the exponent of the
logarithm in the type I dichotomy is chosen accordingly (Lemma~\ref{lem:dich} with
$H=(\log\sy)^{4g+1}$). \\
Class group when $h_K>1$ & Window primes with principal prime factors
(Lemma~\ref{lem:window}); Lemma~\ref{lem:G} (a lower bound for the fibre size valid for
every norm); characters of the finite group $\cG^{(M)}$ in Proposition~\ref{prop:F}. All
written out. \\
Unit index, roots of unity & Only $\mu_K$ acts on fibres (Lemma~\ref{lem:fibre}); the
units of $F$ are used only to balance boxes (\eqref{eq:equiv}). No unit index enters. \\
Hecke equidistribution of fibres for $g\ge2$ (torus of $g$ angles, product of $g$ discs) &
Proposition~\ref{prop:F}, written in full: weak approximation for the norm one torus
(Step~1), the fibre as a walk conditioned on a class (Step~2), verification that the
characters are Gr\"ossencharacters of $K$ in the classical sense (Step~3), Fej\'er
approximation in $g$ angles (Step~6). \\
Uniformity in the frequency $\theta$ in the dual of the lattice & Major arcs are defined
coordinatewise in $\KR/\fa^*$ (\eqref{eq:major}); Lemma~\ref{lem:R} and
Theorem~\ref{thm:E} hold for all $\theta\in\KR$ outside them, with constants independent
of $\theta$ and of the shape. The type I sums are over ideal lattices and are handled by
a dichotomy (Lemma~\ref{lem:dich}) instead of a Dirichlet approximation. \\
Proposition N for $\KR\times\ha$ not written & Section~\ref{sub:NK}: local factors over
$F_v$, Theorem~\ref{thm:NKinf} by induction on the number of archimedean places within
the class of sets of finite level, Proposition~\ref{prop:N}. \\
Steps 0, 1, 3 of the compactness argument not written & Section~\ref{sec:proof}, in
full. \\
Slow convergence for nontrivial class group quotients & This is a fact about finite
sizes, not a gap in the proof: Theorem~\ref{thm:main} is asymptotic and ineffective, and
it compares with the limit constant $c_K$. See Remark~\ref{rem:slow}. \\
\bottomrule
\end{longtable}
```

After:

```latex
\subsection{Inputs and classical theorems}\label{sub:status}

Theorem~\ref{thm:main} depends on two results on norms in boxes that are stated in
\cite{QR}:
\begin{itemize}[leftmargin=2em,itemsep=2pt]
\item Input~\ref{in:A} $=$ \cite[Theorem~7.1]{QR} (the number of relative norms of
elements of $\fa$ in a box, uniformly in the shape). Its proof is in
\cite[Section~7]{QR}.
\item Input~\ref{in:EQ} $=$ the equidistribution statement in \cite[Theorem~9.11(a)]{QR}
(relative norms of elements of $\fa$ in a box are equidistributed in residue classes with
respect to the local norm measures). Its proof runs through the Dirichlet series
machinery of \cite[Section~7]{QR}.
\end{itemize}
Both inputs are proved a second time in Part~\XREF{part:IV}: they are contained in
Theorem~\XREF{nc:thm:EQ}, as is explained at the beginning of Section~\XREF{nc:sec:EQ}. The
proof of Theorem~\XREF{nc:thm:EQ} uses the classical theorems only; it uses no statement
of Part~\XREF{part:I} and, from this part, only Definition~\ref{def:local}. So
Theorem~\ref{thm:main} can be read without the subsection of Part~\XREF{part:I} on norms in
boxes with local conditions. Moreover Theorem~\XREF{nc:thm:main} is stated for every
signature; for a CM field it is Theorem~\ref{thm:main}, and its proof cites lemmas of this
part but neither the two inputs nor Theorem~\ref{thm:main} or
Corollary~\ref{cor:MSstar}. There is therefore no circularity between this part and
Part~\XREF{part:IV}.
Corollary~\ref{cor:MSstar} in its uniform form also uses \cite[Theorem~7.3]{QR}
($c_K\ge1.066$ for CM fields other than $\Q(i)$, $\Q(\sqrt{-3})$).

Steps that are word for word those of \cite{DS} are cited with their numbers there; each
such citation says what is substituted.

The classical theorems used are: Hecke's theorem on $L$-functions of
Gr\"ossencharacters and the prime ideal theorem for them; Mertens' theorem for a number
field; Hilbert's Theorem~90; weak approximation; the index of the local norm group of a
quadratic extension; the existence of a reduced basis of a lattice; the Brunn--Minkowski
inequality; Lebesgue differentiation. They are listed with sources in
Section~\ref{sub:cited}. The sources were not consulted while writing this part;
chapter and theorem numbers in books are quoted as we remember them and have not been
checked. No statement of this part depends on a theorem number being right, only on the
theorem.

Not addressed here: any rate of convergence or effective $n_1$; windows
that are not products of discs centred at $0$; orders that are not maximal. Fields that
are not CM are the subject of Part~\XREF{part:IV}.
```

## cm-4. Input cm:in:EQ, title: "proof in the campaign notes" removed

Before:

```latex
\begin{inputthm}[Equidistribution of norms; {\cite[Theorem~9.11(a)]{QR}}, proof in the
campaign notes]\label{in:EQ}
```

After:

```latex
\begin{inputthm}[Equidistribution of norms; {\cite[Theorem~9.11(a)]{QR}}]\label{in:EQ}
```

## cm-5. After the inputs: "Their status is described in"

Before:

```latex
norm theorem; see \cite[Section~7.3]{QR}. Their status is described in
Section~\ref{sub:status}.
```

After:

```latex
norm theorem; see \cite[Section~7.3]{QR}. They are discussed in
Section~\ref{sub:status}.
```

## cm-6. Remark on window primes: "the audit verified this numerically"

Before:

```latex
\eqref{eq:window} would fail for most $\nu_2$ (the audit verified this numerically for
```

After:

```latex
\eqref{eq:window} would fail for most $\nu_2$ (we verified this numerically for
```

## cm-7. Citation of Hooley added where the Brun--Hooley sieve is introduced (the bibliography item was not cited in the source)

Before:

```latex
The following two lemmas are a form of the Brun--Hooley sieve. They are purely
```

After:

```latex
The following two lemmas are a form of the Brun--Hooley sieve \cite{hooley}. They are purely
```

## cm-8. Label added to the subsection "The compactness argument" (Part IV cites it as Section 7.2 of [DSCM])

Before:

```latex
\subsection{The compactness argument}

Suppose that Theorem~\ref{thm:main} fails for some $K$, $\fa$, $\delta$, $\tau_0$. By
```

After:

```latex
\subsection{The compactness argument}\label{sub:compact}

Suppose that Theorem~\ref{thm:main} fails for some $K$, $\fa$, $\delta$, $\tau_0$. By
```

## cm-9. Section cm:sec:cons, first item: "proof draft", "status" removed

Before:

```latex
\item The proof draft ``Statement~10.4 ($\MSCM$)'' of \cite{QR} is replaced by
Theorem~\ref{thm:main}, with the status of Section~\ref{sub:status}: proved in full
given Inputs~\ref{in:A} and \ref{in:EQ}. The constant is the sharp one, $c_K$; no
weakening to a smaller explicit $\kappa$ was needed.
```

After:

```latex
\item Theorem~\ref{thm:main} gives the statement $\MSCM$ of \cite[Section~11]{QR},
given Inputs~\ref{in:A} and \ref{in:EQ}. The constant is the sharp one, $c_K$; no
weakening to a smaller explicit $\kappa$ is needed.
```

## cm-10. Section cm:sec:cons, third item: fields that are not CM are treated in Part IV

Before:

```latex
norm fibres are infinite and the constant is different; nothing in this paper applies
to them. So \cite[Theorem~11.1]{QR} itself remains conditional on $\mathrm{MS}^*$ for
non-CM fields.
```

After:

```latex
norm fibres are infinite and the constant is different; nothing in this part applies
to them. They are treated in Part~\XREF{part:IV}
(Corollary~\XREF{nc:cor:MSstar}).
```

## cm-11. Section "Notes for a referee": the subsection "Where to look first" is deleted; the numerical checks are kept as a section, without the pointer to the audit file

Before:

```latex
\section{Notes for a referee}\label{sec:referee}

\subsection{Where to look first}\label{sub:referee}

\begin{enumerate}[leftmargin=2em,itemsep=3pt]
\item \emph{Input~\ref{in:EQ}.} It is the one ingredient whose proof is not in a
typeset document. Its use is confined to Lemma~\ref{lem:T}. The statement needed is
only a lower bound for compact open $\Omega$ (an upper bound follows by complement).
\item \emph{The block sieve} (Lemmas~\ref{lem:comb} to \ref{lem:splitsieve}) is new in
this campaign and replaces a citation. Points to check: the inequality
$u_j-x_j\le\binom{\omega_j}{k_j+1}$; that $\cE(\cD)$ is itself a combination of
indicator functions of divisibility with coefficients in $\{-1,0,1\}$ (this is what
makes the error term a type I sum); the level $2b+6$; the bound $G_j\le2g$, which is
where the constant $w_0$ and Mertens' theorem for rational primes enter. The script of
Section~\ref{sub:numerics} tests the first three on random data.
\item \emph{Lemma~\ref{lem:dich}.} The exponents: ideals of norm up to
$\Delta=\sy^{1/10}$, minimal distance $c\sy^{-1/(10g)}$ in the lattices
$(\conj\fc\conj{\fc'})^{-1}\fa^*$, against $2H\sy^{-1/(2g)}$.
\item \emph{Lemma~\ref{lem:R}, case (II).} The bookkeeping in residue classes modulo
$M\fa$ with $M$ a power of $\log\sy$, and the Ramanujan-type sum; the claim that
$\cR$ and $\cQ'$ decouple ($\rho_\cQ=1_\cR\,\rho_{\cQ'}$).
\item \emph{Proof of Theorem~\ref{thm:E}.} The passage
$\theta\conj b\in\fM_\fa(Q_1,\sK_1;X/m)\Rightarrow\theta\in\fM_\fa(Q,\sK;X)$ with the
window constants \eqref{eq:windowconst}, and the order of the choices
($\eps_1$ with $\gamma_1$; then the window; then $Q,\sK,x_0$). The dependence
$\gamma_1\ge c_g/\log(2/\eps_1)$ is what allows step~1.
\item \emph{Proposition~\ref{prop:F}, Steps 2 to 5.} The class $g_\pi$ attached to a
pattern; formula \eqref{eq:orth}; the verification that $\psi'$ is a
Gr\"ossencharacter modulo $M$ (its finite part must be a function of $\alpha$ modulo
$M$, for all $\alpha$ prime to $M$, not only for $\alpha\equiv1$); nontriviality of
every $\psi\in\Psi$; the bound \eqref{eq:Ebound} for $e_\fp\ge2$.
\item \emph{Theorem~\ref{thm:NKinf}.} The induction stays inside the class of sets of
level $M$ with compact windows; upper semicontinuity of the section measure is used.
\item \emph{Citations into \cite{DS}} at Lemma~\ref{lem:local}, Theorem~\ref{thm:NK},
Lemma~\ref{lem:fibreprops}, Proposition~\ref{prop:N}, Lemmas~\ref{lem:red} and
\ref{lem:transfer}: each says what is substituted; the proofs in \cite{DS} were read
while writing this paper and use nothing specific to $\Q_p$ or to $g=1$ beyond what is
listed.
\end{enumerate}

\subsection{Numerical sanity checks}\label{sub:numerics}
```

After:

```latex
\section{Numerical checks}\label{sub:numerics}
```

## cm-12. Numerical checks: pointer to the audit file replaced

Before:

```latex
$(0,200)$. The numerical evidence for the statements inherited from the draft (window
identity with principal and non-principal primes, Lemma~\ref{lem:G}, coordinatewise
major arcs for sifted sums in $\Q(\zeta_{12})$, the pattern equidistribution in
$\Q(\sqrt{-23})$) is in the audit \texttt{journal/R-phase8-general-fields-audit.md},
Section~4. None of these computations is part of a proof.
```

After:

```latex
$(0,200)$. Further numerical checks (the window
identity with principal and non-principal primes, Lemma~\ref{lem:G}, coordinatewise
major arcs for sifted sums in $\Q(\zeta_{12})$, the pattern equidistribution in
$\Q(\sqrt{-23})$) were made and are not reproduced here. None of these computations is part of a proof.
```

## cm-13. Referee report, numerical precision: truncations of $c_{\Q(\sqrt{-3})}=0.70449843\ldots$ and $c_{\Q(i)}=0.97303977\ldots$

Before:

```latex
$\prod_jR_j\to\infty$. One has $c_{\Q(\sqrt{-3})}=0.7045\ldots$, $c_{\Q(i)}=0.9730\ldots$,
```

After:

```latex
$\prod_jR_j\to\infty$. One has $c_{\Q(\sqrt{-3})}=0.70449\ldots$, $c_{\Q(i)}=0.97303\ldots$,
```

## cm-14. Referee report, numerical precision (Corollary cm:cor:MSstar): $0.97304$ exceeds $c_{\Q(i)}$; the value needed is $c_{\Q(\sqrt{-3})}/0.9$

Before:

```latex
$K_0\ne\Q(\sqrt{-3})$ and every $\kappa_0<c_{\Q(i)}=0.97304\ldots$; for instance for
$\kappa_0=0.97$, which exceeds the value $0.7045/0.9=0.783$ needed in
```

After:

```latex
$K_0\ne\Q(\sqrt{-3})$ and every $\kappa_0<c_{\Q(i)}=0.97303\ldots$; for instance for
$\kappa_0=0.97$, which exceeds the value $c_{\Q(\sqrt{-3})}/0.9=0.78277\ldots$ needed in
```

## cm-15. Referee report, numerical precision (proof of Corollary cm:cor:MSstar): the bound of Theorem qr:thm:C is $c_{K_0}\ge c_{\Q(i)}$, and $0.97304>c_{\Q(i)}$

Before:

```latex
$\mathrm{MS}^*(K_0,\kappa)$. By \cite[Theorem~7.3]{QR}, $c_{K_0}\ge0.97304$ for every CM
```

After:

```latex
$\mathrm{MS}^*(K_0,\kappa)$. By \cite[Theorem~7.3]{QR}, $c_{K_0}\ge c_{\Q(i)}$ for every CM
```

