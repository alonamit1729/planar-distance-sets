# R, phase 10: final read of Document 2 (`paper/quadratic-rigidity.tex`)

Role: independent final reviewer, one session, 19 Dec 2026. Object: "Toward quadratic arithmetic rigidity of
extremal planar distance sets" (73 pp before, 77 pp after my edits). I read the whole .tex, the writer's change
log (`W-phase9-doc2-integration.md`), `JOURNAL.md`, the referee report on Document 3, the main theorem and
Section 1.3 of `paper/dense-subsets.tex`, and the parts of `N-phase8-non-cm.md`, `N-phase9-non-cm.md` and the
phase 7 audits needed to check statuses. Files written: `paper/quadratic-rigidity.tex`, `.pdf`, and this report.
No git command was run.

## Verdict

**Ready to deliver as a research report**, with the status labels as they now stand. I found no wrong
mathematical statement in the material that had not been reviewed. I found one wrong rounding (abstract), one
sentence that claimed "open" for cases the paper's own bounds settle (Remark 7.21), several status statements
that were out of date after phase 9, and one "Theorem" that I could not verify in full and downgraded.
Nothing was strengthened.

## Verdict per item

Sections 2 to 5, 6.3 to 6.7, 7, 8 were audited in phases 2 to 5; I read them as a referee and re-derived
the short proofs (structure, robustness, conjugates, Theorem R, circumcentre lemma, Theorem B2, Theorem S,
Brunn-Minkowski, diamond proposition). No objection. Their labels match the journals.

| Item | Verdict | Status now in the text |
|---|---|---|
| Lemma 6.3 (box set is a dense subset of a model set) | correct; all steps re-derived (lcm, norm identity, unit balancing, the count $2^d2^{r_1}\pi^{r_2}2^{r_2}\le8^d$, the small case) | single independent reader |
| Lemma 6.4, proof as rewritten with $m^{-1}$ | correct ($\prod\rho^k\le\prod R''$, $(N\mathfrak a')^k\ge N\mathfrak a''$) | reviewed (R8) + proof as written re-derived |
| Remark 7.21 | arithmetic right (1.69 at $g=9$, 1.19 at $g=8$). "Open only for degrees 4 to 16" was misleading: the finer bounds in the proof of Theorem C settle e.g. $g=6,7$ ($112.7/42$, $287.1/6$ against $1.5513^2=2.407$). Reworded; no new claim beyond numbers already in the proof | checked and corrected |
| Section 9: Lemma 9.1, Theorem 9.2, sketch of 9.4, Theorem 9.6 (abbreviated proofs) | correct as written; Lorentzian $\frac12$ and complex $\frac1\pi$ two-set bounds re-derived; $\mathbb Z_2[\sqrt{-2}]$ computation right | unchanged labels; listed in 14.5 as re-derived |
| Theorems 9.7, 9.8, 9.11, 9.12 (statements only) | statuses match R6, R7 (the paper's 9.11 (a),(b),(c) are E's LG$_{CM}$, P$_{CM}$(a), P$_{CM}$(b), all audited correct; E's wrong (c) is not stated). Not re-derived by me | unchanged |
| Remark 10.2 | correct as a translation | checked |
| **Theorem 10.3** | compared with the Main Theorem of `dense-subsets.tex`: Document 2 had a paraphrase ("contained in a disc of radius $R$", "$|S|\ge\delta\pi R^2$"). Now repeats the wording of Document 3 for $\mathbb Z[i]$ (centred disc, density relative to the lattice disc, $R_0(\delta,\tau)$, the "equivalently" sentence), with the any-centre remark quoted, and the deduction of MS$^*(\mathbb Q(i),\kappa)$ written out (constant 10, $n_1>10R_0^2$) | Theorem, audited once (R7, notes) + one referee reading of the paper (R9) |
| Section 10.2 sketch | agrees with Document 3, Section 1.3, step by step | sketch |
| Statement 10.4 (MS$_{CM}$) | label honest (proof draft; R8 0.90 / 0.60). Closing sentence corrected: Document 3 treats $\mathbb Z[\omega]$ as proved (one referee pass) and the seven other class-number-one fields as a proof draft | proof draft |
| **Theorem 11.1** | proof re-derived line by line. Every hypothesis is explicit: (A), (B$'[c_1,c_0,\delta]$), (C$[\theta,\delta_0,C_0,T_\theta]$), $\delta<\delta_0/3$, MS$^*(\kappa_0)$; $c\le\min(c_1,1)$, $c<c_0\min(\theta,\kappa_0)$. Choice of $s$, $\delta'=e^{-T_*}M^{-d}$, finiteness of the data for $n_1^*$, monotonicity of $t/\sqrt{\log t}$, the final chain of inequalities, items 2 and 3: all correct. Price's unverified claims: all of (A), (B$'$), (C); the constants $c_1<1$, $c_0<0.9$, $\theta<1$ are readings of proofs, not statements of the manuscript (said in the text). MS$^*$: theorem for $\mathbb Q(i)$, proof draft for other CM fields, open for non-CM | conditional theorem; implication audited (R8) and re-derived |
| Threshold | $0.9\times0.9730=0.87570$; $(1-1/5770)\times0.9730=0.9728$; $0.7045/0.9=0.783$; $0.7045/0.9730=0.724$; room factors $1.24,1.43,1.36,1.98$: all right | checked |
| Remark 11.2(3) | needed Lemma 6.4 to pass from the box field to $K(P)$; now said | made precise |
| Corollary 11.3 | correct as an implication; the last sentence ("$K(P)\ne\mathbb Q(i)$") is still conditional on (A), (B$'$), (C): now said explicitly | conditional; status of MS$_{CM}$ |
| **Remark 11.4** (0.634) | deduction correct: $0.9\times0.7045=0.63405$; $s\to0$ is allowed by Theorem B2. Hypotheses were under-stated: it needs MS$^*(\kappa_0)$ for all fields incl. non-CM, the constants condition, and the $\mathbb Z[\omega]$ case of Document 3. Rewritten with a three-line proof | conditional; single independent reader |
| Section 11.3 | correct ($0.7045/0.81=0.870<0.8757$); honest about near-extremal versus extremal, no finite $k$, no exact extremizers | checked |
| Section 12, formulas (12.1), (12.2) | (12.2) follows from (12.1) and the class number formulas; re-derived | re-derived |
| **"Theorem" 12.3** | (a) quartic: proof in N8 re-derived (bounds $A\ge1.6875$, $R_K/R_F\ge\log\lambda_K$, Hua, tail $d_F\ge137$) and the finite computation rerun with my own PARI program (below): exactly the five fields $d_F\in\{5,8,12,13,17\}$ fail the bound $1.96$, the same nine quartic fields appear, and all nine values agree to four digits; minimum $1.37804$ at $d_K=-507$. (b) sextic and (c) finiteness: **not checked** (203 315 cubic fields; 7 % margin on an unverified constant). | **downgraded**: environment changed from Theorem to Statement; (a) "single independent reader", (b), (c) "Claim" |
| Rest of Section 12 | reports unreviewed notes; labelled so. Added one sentence pointing to N's phase 9 note (unreviewed, not used). "Finitely many in each degree" in 12.5 now attributed to the claim (c) | not reviewed |
| Section 13 | no novelty claim beyond "the search did not find"; I did not redo the searches | unchanged |
| Status tables (1.5, 3.2) | corrected: Document 3 has had a referee reading (R9: 0.93 / 0.82); $\mathbb Z[\omega]$ moved out of the proof-draft row (proved in Document 3, one reader, 0.92 / 0.77); Lemma 6.3 row added; non-CM row split into quartic (one reader) and sextic (claim) | updated |

## Consistency checks

- Numbers: 0.7045 ($=0.638909\cdot2\sqrt3/\pi$), 0.6389, 0.9730 ($=0.764224\cdot4/\pi$), 1.066, 1.3780, 0.10,
  $2.6\cdot10^{-6}$ ($G=26/\delta\le10^7$), 0.8757, 0.634, 0.724, 0.783 are used consistently. **1.1549 was rounded
  to "1.155" in the abstract** ("at least 1.155" is false); now "1.154".
- Probabilities quoted (0.97/0.90/0.97; 0.93; 0.85; 0.90/0.60) match R7, R8. Seventeen families, minimum ratio
  0.998: matches the table in `R-phase7-main-theorem-audit.md`.
- No em-dash in the source. "New mathematics" in 1.4 replaced by "mathematics produced in the campaign".
- Abstract and introduction: no overclaim found; the abstract now says who checked the non-CM constants.
- Erdős–Fishburn: Remark 1.2, Corollary 3.3 and Section 11.3 are explicit about "at most $k$" versus "exactly
  $k$", about the original paper not having been consulted, and about the gap between "$D(P)\le cn/\sqrt{\log n}$
  implies triangular lattice" and a description of extremizers.
- Cross-references: build has no undefined reference. Numbering of Lemma 6.3, 6.4, Remarks 7.21, 10.2, 11.4,
  Theorem 10.3, 11.1, Corollary 11.3, Section 14.5 is unchanged. Section 1 has one new subsection, so the old
  1.1 to 1.4 are now 1.2 to 1.5 (status table: 1.5).

## Changes made to the .tex

1. Abstract: non-CM sentence (1.154; who checked).
2. Conventions: two new labels, "Proved here; single independent reader" and "Claim"; "Who did what" mentions
   the final read.
3. New Section 1.1 "Summary in one page": (i) proved without conditions, (ii) the conditional main theorem
   with all hypotheses and 0.8757, (iii) open. About 45 lines.
4. Section 1.4 (state of MS$^*$) and the status table 1.5: updated as in the table above.
5. Lemma 6.3, Lemma 6.4: status lines.
6. Remark 7.21: corrected sentence on the open range.
7. Theorem 9.7 (LG): status mentions the R9 re-derivation of the new route for (b).
8. Theorem 10.3: wording of Document 3; any-centre remark; consequence for MS$^*$ written out; "Status" items
   "The text" and "The Eisenstein integers" updated with the R9 referee reading.
9. Statement 10.4: closing sentence.
10. Remark 11.2(3), Corollary 11.3 (last sentence; a paragraph after the proof), Remark 11.4 (rewritten).
11. Section 12: opening paragraph; Theorem 12.3 becomes Statement 12.3 with split status; a paragraph giving
    the proof of (a) as I checked it; 12.5 wording. All references changed to "Statement".
12. Section 14.1 items 3 and 5; Section 14.5 rewritten ("Material added in this version, and who has read it":
    a list with a single independent reader, and a list still read by nobody but the author).
13. Appendix A, note (4).

Build: `latexmk -pdf -interaction=nonstopmode quadratic-rigidity.tex`, exit 0, no errors, no undefined
references, no overfull boxes; 77 pages; `latexmk -c` run.

## Downgraded

- Theorem 12.3 -> Statement 12.3; parts (b), (c) labelled "Claim" (not checked by anyone but the author).
- Nothing else. Corollary 11.3 and Remark 11.4 keep their content with hypotheses made explicit.

## Still doubtful

1. Everything about arbitrary planar sets rests on the unrefereed manuscript and on three readings of its proofs.
   The number 0.8757 is as good as the reading $c_0=0.9-o(1)$, which R3 rated "plausible", not "confirmed".
2. Statement 12.3(b), (c) and the rest of Section 12; the notes of N, phase 9.
3. Theorems 9.7, 9.8, 9.11, 9.12 are stated without proof here; I checked their status, not their proofs.
4. Theorem 10.3 has now had two layers of AI reading and no human reading. External citations (Hecke for
   Grössencharacters mod $M$, Hall–Tenenbaum Theorem 01, Iwaniec–Kowalski Lemma 6.3, Louboutin, Delange) were
   not opened by anyone at the source.
5. Hua's inequality $L(1,\chi_d)<\frac12\log d+1$, used in 12.3(a), is quoted from memory by N and by me.
6. Odoni (1978) and Erdős–Fishburn (1996) remain unread.
7. In Theorem 11.1 the letter $M$ denotes both the integer $\mathrm{lcm}(1,\dots,\lfloor e^{T_*}\rfloor)$ and the
   model set $M(\mathfrak a,R)$. Harmless; left as it is.

## Worth remembering (for the coordinator)

- Document 2 and Document 3 now agree on the wording of the main theorem for $\mathbb Z[i]$; if Document 3's
  statement changes, Theorem 10.3 of Document 2 must change with it.
- The abstract of any summary should say 1.154 or 1.1549 for the sextic constant, never 1.155.

## Appendix: the program for Statement 12.3(a)

Run as `gp -q q.gp < /dev/null` (PARI/GP; under two minutes). Output: `m_K=1.37804` for $d_K=-507$; for
$d_F<140$ only $d_F=5,8,12,13,17$ have bound below $1.96$ (bounds $1.363$, $0.982$, $1.295$, $1.011$, $1.017$);
nine fields with $(d_K,m_K)$ = $(-275,1.8249)$, $(-400,2.5268)$, $(-448,1.5808)$, $(-1792,2.5626)$,
$(-1728,2.0235)$, $(-5616,2.7949)$, $(-507,1.3780)$, $(-1156,1.8202)$, $(-2312,2.7315)$, all with $w=2$, two real
embeddings, class groups certified by `bnfcertify`.

```gp
default(parisize, 400000000);
\\ m_K for K = F(u), u^2 - t u + 1 = 0, F = Q(sqrt d), t = (a + b sqrt d)/2
mK(d,a,b)={
  my(F,t,rel,rnf,K,bK,r,E,pr,dec,Nd,L1,rhoF,rhoK,beta,w,hF,RF,dK);
  F=bnfinit('y^2-d,1); t=(a+b*'y)/2;   \\ y = sqrt d
  rel='x^2-Mod(t,F.pol)*'x+1;
  rnf=rnfinit(F,rel);
  K=bnfinit(rnf.polabs,1); bnfcertify(K);
  dK=K.disc; Nd=abs(dK)/F.disc^2;
  hF=F.no; RF=F.reg; w=K.tu[1];
  rhoF=2*hF*RF/sqrt(F.disc);
  rhoK=2^K.r1*(2*Pi)^K.r2*K.no*K.reg/(w*sqrt(abs(dK)));
  r=0;E=1.;
  forprime(p=2,20000,
    dec=idealprimedec(F,p);
    for(i=1,#dec, pr=dec[i];
      my(up=rnfidealprimedec(rnf,pr), Np=idealnorm(F,pr));
      if(#up==1,
         if(up[1].e/pr.e==2, r++; E*=1/(1-1./Np), E*=1/(1-1./Np^2)))));
  L1=rhoK/rhoF;
  beta=2.^(1-r)*sqrt(L1*E/(Pi*rhoF));
  [dK, r, w, K.r1, beta*(2/Pi)*(1/2)*sqrt(F.disc*Nd)];
}
print(mK(13,1,1));
\\ step (e),(f)
lam(t)=(t+sqrt(t^2-4))/2;
{forstep(d=5,139,1, if(!isfundamental(d), next);
  my(F=bnfinit('y^2-d,1), X=d/(F.no*F.reg), s=sqrt(d), best=10^9, lst=List());
  \\ enumerate t=(a+b s)/2, a=b*d mod 2, t>2, |t'|<2
  for(b=1,40, forstep(a=-80,400,1, if((a-b*d)%2, next);
     my(t=(a+b*s)/2, tc=(a-b*s)/2); if(t>2 && abs(tc)<2, if(t<best,best=t); if(t<60, listput(lst,[a,b,t])))));
  my(lb=1.6875*log(lam(best))*X/Pi^2);
  if(lb<1.96, print("d=",d," X=",X," lam_min=",lam(best)," bound m^2>=",lb);
     my(cut=exp(1.96*Pi^2/(1.6875*X)));
     for(i=1,#lst, if(lam(lst[i][3])<cut, print("   t=(",lst[i][1],"+",lst[i][2],"sqrt d)/2 lam=",lam(lst[i][3])," ",mK(d,lst[i][1],lst[i][2])))) ) );
}
quit
```
