# The six crossings in the labelled (5,7) slice

Write $e=p_1=(1,0)$, $p_0=0$, $q=p_2$, and $D_{ij}=|p_i-p_j|^2$.
Work on the open set of distinct points with no extra class equalities.
All statements about the six rows of the [table](README.md) are restricted to this set.
Use $J(x,y)=(-y,x)$ and $R_q=[q,Jq]$ when $q$ is a unit vector.

## Two circles

Suppose $z$ must have the same distances as $w$ to two distinct centres $A,B$.
Use the frame $b=B-A,Jb$ at $A$, writing $z-A=Xb+YJb$ and $w-A=Ub+VJb$.
After division by $|b|^2$, subtraction of the two equations gives $2(X-U)=0$.
Removing $(X-U)(X+U)$ from the first equation leaves

$$X=U,\qquad (Y-V)(Y+V)=0.$$

Thus $z=w$ or $z$ is the reflection of $w$ in $AB$. These are equivalent
equations by invertible row operations, so they preserve Jacobian rank on
solutions. The frame change is invertible even if its centres vary with the base.

In each row below there are three base parameters, and $z$ is free before imposing
the two circles. The sixth ambient coordinate is removed by a regular scalar
equation. For 20 it is $|q|^2=1$ and the base is $(q,p_4)$. For 57, 60, 63 and 71
it is also $|q|^2=1$, with $q$ and the remaining free point as base. For 73 use
$|p_4|^2=|p_3-q|^2$ to eliminate the radius of $p_4$, positive by validity.
The base is $p_3$ and the direction of $p_4$.

| Type | $A,B$ | $z$ | $w$ | Published sheet |
|---|---|---|---|---|
| 20 | $0,e$ | $p_3$ | $e-q$ | reflection |
| 57 | $0,e$ | $p_4$ | $e-p_3$ | equality |
| 60 | $0,e$ | $R_q^T p_4$ | $e-p_3$ | reflection |
| 63 | $e,p_4$ | $p_3$ | $p_4+e$ | equality |
| 71 | $q,p_4$ | $p_3$ | $p_4+q-e$ | equality |
| 73 | $0,e$ | $q$ | $e-p_3$ | equality |

For 60 the distances of $z$ to $0,e$ are those of $p_4$ to $0,q$.
For 63 and 71 put $a=0,e$ respectively. The distances of $w$ to $A,p_4$
are $|p_4-a|,|A-a|$. These give exactly the two remaining coincidences in
each case, allowing a change of spanning differences in a triple class.

The sheets meet when $V=Y=0$. In 20, $V=-y_2$ is a local coordinate on the
unit circle there, and $q=e$ is excluded. In 57, 60 and 73, $V=-y_3$.
For 63 and 71,

$$V=\frac{\det(p_4-A,A-a)}{|p_4-A|^2}.$$

At a zero its derivative in $p_4$ is nonzero since $A\ne a$.
Consequently $Y-V,Y+V$ are independent coordinates after eliminating $X$.
Every crossing has rank 2 and local model $\mathbb R^2\times\{uv=0\}$.
Elsewhere the rank is 3. This proves that there are exactly two local smooth
sheets and no additional lower-dimensional pieces.

## Reading off the entire intersection

Set $z=w$ and $V=0$. For 20 this forces $q=-e,p_3=2e$.
For 57 and 73 take $s=x_3$. For 60 put $\alpha=1-x_3$.
For 63 take $s=x_4$. For 71 write $p_4=e+\lambda(q-e)$
using $q\ne e$, so $p_3=p_4+q-e$. These give all the rows of the table.
For 73 the rotation making $p_4$ from $(2s-1)e$ has first column
$p_4/(2s-1)$, a unit vector even if $2s-1<0$. Conversely the indicated
special parameters make $z=w$ and $V=0$. The word “boundary” in the code
denotes this parameter slice. Both signs of the transverse parameter are allowed.

Type 60 has $p_3=(1-\alpha)e$ and $p_4=\alpha q$. If $q=-e$ then
$D_{34}=1=D_{01}$, forbidden. Since $q=e$ is also excluded, the four
nonzero points lie two apiece on distinct lines through the origin.
Every valid crossing of this type has exactly the collinear triples 013 and 024.

## Exact coverage check

The forward check substitutes the special parameters in the saturated basis.
For the reverse check, recover the parameters as above and use $q$ itself
for the unit pair when relevant. For 71 recover $\lambda$ by projection onto
$q-e$, dividing by $D_{12}$. For 73 use $(2s-1)p_4/D_{23}$.
The verifier adjoins an inverse of the relevant nonzero distance and checks
all six coordinate identities and the unit-pair identity when applicable by
polynomial reduction. Every real unit pair admits an angle.

The tests also compare the saturated ideals with compact generators. For 71
retain $(q+e)\cdot(p_4-e)=0$ along with the graph, circle and determinant.
It follows on the valid set from $(q+e)\cdot(q-e)=0$, but at $q=e$ the
determinant alone vanishes for every $p_4$. Saturation can retain excluded
points in the algebraic closure, so the open conditions still matter.
