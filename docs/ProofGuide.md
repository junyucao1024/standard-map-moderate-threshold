# Why the entropy bound holds from $1565/\pi$

The proof gives a single estimate for a closed ray of parameters. The
main step is a bound on the mean logarithmic expansion lost when
multiplying a sequence of transfer matrices. The proof controls this
loss at **every positive integer length**. All arithmetic constants
below represent exact rationals unless an approximation is indicated.

The two independent statements are in [Challenge.lean](../Challenge.lean).
The proof ends in [Solution.lean](../Solution.lean). A good starting
point for reading it is [loss_control](../StandardMapModerateThreshold.lean),
where two estimates meet at $K=10000$.

## 1. From products to entropy

Use companion coordinates $q_0=x$ and $q_{-1}=x-y$ modulo one. Set
$K=2\pi k$, $M=K+4$ and $v_i=2+K\cos(2\pi q_i)$. The recurrence and
its transfer matrix are

$$
q_{i+1}=2q_i+k\sin(2\pi q_i)-q_{i-1}\pmod 1,\qquad
A_i=\begin{pmatrix}v_i&-1\\1&0\end{pmatrix}.
$$

Write $D_n$ for the integral of $\log_M\lVert A_{n-1}\cdots A_0\rVert$
over normalized area $m$. The norm is the Euclidean operator norm.
Measure preservation turns the integrated loss per step into

$$
\beta_n=D_1-D_n/n,\qquad n>0.
$$

[Entropy/Transfer](../StandardMapModerateThreshold/Entropy/Transfer.lean)
identifies the entropy defined using measurable partitions with the one
in the [OAI development](../OAI/Dynamics/StandardMap). Its entropy
identity and convergence of the integrated averages give

$$
(H\,k).\mathrm{toReal}=\log M\cdot\lim_{n\to\infty}D_n/n.
$$

For $|z|=1$ the polynomial
$P(z)=(K/2)(z^2+1)+(2+\mathrm{i})z$ has the norm of the first column
of the transfer matrix at phase $z$. The operator norm bounds this
column norm. Jensen's formula at zero therefore gives
$\log M\cdot D_1\ge\log|P(0)|=\log(\pi k)$. See
[Entropy/SingleStep](../StandardMapModerateThreshold/Entropy/SingleStep.lean).

It remains to prove $\textsf{LossControl}$, namely
$2000^2\beta_n<35200$ for every $n>0$. Taking the limit replaces the
strict inequality by a weak one. Since $35200/2000^2=11/1250$, this
is exactly the coefficient needed in
[Entropy/Bounds](../StandardMapModerateThreshold/Entropy/Bounds.lean).

## 2. Reduce infinitely many lengths to a first crossing

Subadditivity of $D_n$ gives $\beta_n\le\beta_{an}$ for every positive
integer $a$. Any violation has a multiple beyond the chosen starting
length. The triangle inequality for products and $D_1\le1$ also give

$$
(n+1)\beta_{n+1}\le n\beta_n+2.
$$

Fix a scale $Q$ and level $b$. Once $Q\beta_{n_0}<b$ has been proved,
the first $N\ge n_0$ with $Q\beta_N\ge b$ would satisfy $N>n_0$ and
$N(Q\beta_N-b)\le 2Q$. This argument does not assume monotonicity in
$n$. See [Comparison/Crossing](../StandardMapModerateThreshold/Comparison/Crossing.lean).

| Angular kick | $Q$ | $n_0$ | Initial upper bound on $Q\beta_{n_0}$ | Level $b$ |
| --- | ---: | ---: | ---: | ---: |
| $3130\le K\le10000$ | $4\,000\,000$ | 60,000 | $<35200$ | 35,200 |
| $K\ge10000$ | $10^8$ | 300,000 | $<300000$ | 400,000 |

The second comparison gives the stronger inequality $\beta_n<1/250$
on its range. Both comparisons include the common endpoint.

## 3. Control where expansion can be lost

[Fields/Peak](../StandardMapModerateThreshold/Fields/Peak.lean) describes
a peak by a real sequence with $u_0=1$ and $|u_i|\le1$ on a finite
window, including its endpoints. On the interior dates the residual
$|v_i u_i-u_{i-1}-u_{i+1}|$ must be small. Compactness makes the
projected events measurable.

| Event | Window | Interior tolerance |
| --- | --- | --- |
| $R_3$ | $[-3,3]$ | $M^{-2}$ |
| $R_5$ | $[-5,5]$ | $M^{-4}$ |
| $\chi$ | $[-12,12]$ | $M^{-11}$ for $\lvert i\rvert\le5$, otherwise $M^{-5}$ |

In particular $\chi\subseteq R_5$. Write $\sigma$ for the scale in
[Large/Period](../StandardMapModerateThreshold/Large/Period.lean).
On this ray $1956.25\le\sigma\le0.625K$, and $\sigma=6250$ for
$K\ge10000$.

### Radius five and the two normalizations

[Large/Partition](../StandardMapModerateThreshold/Large/Partition.lean)
uses the near case if some $j\in\mathbb N$ has
$K(K-j\pi)/2\in[-6,9]$. The other case is its complement. In each
case we cover $R_5$ by two sets. The bounds on their areas use different
scales. For any $c,a,b\ge0$ with $c\le a\sigma K$ and $c\le bK^2$,

$$
c\,m(R_5)\le
\begin{cases}
0.0991a+0.56b & \text{near},\\
0.1482a+0.48b & \text{otherwise}.
\end{cases}
$$

See [Low/RadiusFive](../StandardMapModerateThreshold/Low/RadiusFive.lean)
and [Outer/Together](../StandardMapModerateThreshold/Outer/Together.lean).
Taking $c=\sigma K$, $a=1$, $b=0.625$ bounds both cases by $0.4491$.
Now $2000^2\le0.654\sigma K$, so $2000^2m(\chi)\le0.294$. On the
upper ray the choice $c=10^8$, $a=1.6$, $b=1$ gives
$10^8m(\chi)\le0.751$. These are the only two peak bounds needed for
the starting lengths. No values of $k$ have been discarded.

### Certified areas

The [integer evaluator](../StandardMapModerateThreshold/Certificate/Eval.lean)
represents interval endpoints in units of $1/10000$ and assigns an
upper area cost to a rectangle. A leaf can keep the rectangle, shrink
it, test that it is empty, or use a secant estimate. A failed width
test pays for the whole remaining rectangle. Splitting either axis
adds the two costs. The [soundness proof](../StandardMapModerateThreshold/Certificate/Sound.lean)
first bounds a leaf, then proves `total_sound` by induction on `Tree`.
The lemma `paid_of_total` converts a computed integer equality to a
geometric bound.

The [packed decoder](../StandardMapModerateThreshold/Certificate/Streams.lean)
builds a tree from integer data. The decoder's output still has to pass
the same verifier. The [tables](../StandardMapModerateThreshold/Certificate/Tables)
prove the integer equalities with `decide +kernel`, and
[UniformRows](../StandardMapModerateThreshold/Certificate/UniformRows.lean)
and [OuterRows](../StandardMapModerateThreshold/Certificate/OuterRows.lean)
assemble covers. Neither the search program nor an external numerical
oracle is an input to Lean.

### Radius three by integration

For the moderate range, [Trim/Broad](../StandardMapModerateThreshold/Trim/Broad.lean)
enlarges $R_3$ by relaxing the tolerance to $1/(18M)$. Split according
to whether at least one adjacent potential has magnitude at most $24$.
On the nearby part, order the two neighbors and fix the smaller
absolute potential. For two points in a slice, the corresponding field
entries satisfy a common one-sided bound when $|t|\ge0.011$. Combining
this with the individual bounds on the other side gives a width of at
most $w(t)$ in rescaled coordinates, where

$$
w(t)=\frac{6.012}{\max(2,|t|)}+0.0041+
\mathbf 1_{[-0.011,0.011]}(t).
$$

With $L=24.005$, the integral from $-L$ to $L$ is
$6.012\cdot 2(1+\log(L/2))+0.0041\cdot2L+0.022\le43$.
The change of variables and the two possible orderings give
$K^2m(\mathrm{nearby})\le8.74$.
[Trim/Remote](../StandardMapModerateThreshold/Trim/Remote.lean)
bounds $\sigma K m(\mathrm{remote})$ by $0.232$. Therefore

$$
\sigma K m(R_3)\le0.625\cdot8.74+0.232\le5.7.
$$

This argument removes the separate radius-three subdivision tables.

## 4. The two initial lengths

[Determinant/Short](../StandardMapModerateThreshold/Determinant/Short.lean)
provides a finite determinant test.
[Comparison/Short](../StandardMapModerateThreshold/Comparison/Short.lean)
averages it over an even block of length $n$. For the local error
function $F$ in [Determinant/Average](../StandardMapModerateThreshold/Determinant/Average.lean),
the resulting inequality is

$$
Q\beta_n \le \frac{4Q}{7K}+Q\int F\,dm+
\frac n2 Qm(\chi)+\frac{Q}{10n}.
$$

At $n=60000$ the bounds on the integral term and scaled peak area
are $965$ and $0.294$. At $n=300000$ on the upper ray they are
$730$ and $0.751$. Substitution gives `Low.start` and `High.ray_start`
in [Comparison/Ray](../StandardMapModerateThreshold/Comparison/Ray.lean).
The factor $n/2$ explains why a separate argument for longer blocks is
needed.

## 5. Exclude a crossing for $3130\le K\le10000$

The prefix, return and end effects have to be charged only once.
[Saddle/Average](../StandardMapModerateThreshold/Saddle/Average.lean)
moves a split to a maximal field entry, removes disjoint return
segments and averages over the entire block. Bounds for the remaining
rows use signed determinant estimates.
[Bond/Deletion](../StandardMapModerateThreshold/Bond/Deletion.lean)
deletes small pivots and bounds a sum of row contributions by a
log determinant plus charges for adjacent entries. The same argument
works with $(\delta,C)=(2,2.15)$ in
[Bond/Price](../StandardMapModerateThreshold/Bond/Price.lean)
and $(1.4,1.55)$ in
[Trim/Price](../StandardMapModerateThreshold/Trim/Price.lean).

At a first crossing put $p=2000^2m(\chi)$. The bounds needed in
[Comparison/Region](../StandardMapModerateThreshold/Comparison/Region.lean)
are as follows.

| Quantity | Bound | Where it enters |
| --- | ---: | --- |
| Scaled full and cut means | $Y=167.07,\ Z=90.7$ | `return_bounds` |
| Two charges, each including $11.095p$ | $E=39.57,\ C=31.29$ | `physical_costs` |
| Scaled peak area | $0\le p\le0.294$ | `Low.peak_mass` |
| Joint contribution | $1.073\cdot93164\cdot85560/2000^2$ | [Steer/Projection](../StandardMapModerateThreshold/Steer/Projection.lean) |
| Additional cost of peaks | $3178.63p$ | [Slope/Integral](../StandardMapModerateThreshold/Slope/Integral.lean) and `upperDeal_price` |

The [local tests](../StandardMapModerateThreshold/Units/Conclusion.lean)
supply the input for the peak estimate. The subtraction of $11.095p$
from both $E$ and $C$ in `Region.cost` accounts for the part already
included in those bounds.

With the weights `upperDeal` of
[Comparison/Upper](../StandardMapModerateThreshold/Comparison/Upper.lean),
`Region.necessary` forces the cost to be at least
$35200\cdot0.1601075=5635.784$. Substituting the price bound makes
the upper estimate affine in $p$ and keeps it below $5601.54$ over the
whole interval. The Lean lemma `upperTest` proves the strict inequality
against $5635.784$ directly. This rules out the crossing and proves
`Region.upper_control`.

## 6. Exclude a crossing for $K\ge10000$

Set $x=10^8\beta_N$ at a hypothetical first crossing of $400000$.
Since $N>300000$, the overshoot estimate implies $x<401000$.
[High/Observer](../StandardMapModerateThreshold/High/Observer.lean)
defines the charge $C_N$ and the contribution $P_N$ of simultaneous
failures of the two directional tests.

One ingredient is a geometric exclusion on each rescaled interval.
[Expansion/Pull](../StandardMapModerateThreshold/Expansion/Pull.lean)
asks for a measurable subset of length at least $0.0321\sqrt M$
separated from every matching point by more than $12/M^2$.
[Comparable/Gap](../StandardMapModerateThreshold/Comparable/Gap.lean)
proves this uniformly, splitting on whether the second normalized
speed is at most $1/8$. [Expansion/Reduction](../StandardMapModerateThreshold/Expansion/Reduction.lean)
passes the exclusion to the local tests. Together with
[Zoom/Early](../StandardMapModerateThreshold/Zoom/Early.lean),
[Decay/Integral](../StandardMapModerateThreshold/Decay/Integral.lean)
bounds the integral of the maximum over two independently capped
lengths. This gives $C_N\le6200$.

The joint failure estimate and the comparison after removing returns
now give

$$
P_N\le \frac{1.04}{10^8}\left(\frac{x+10000}{0.32}\right)^2<17200,
\qquad
0.1x\le13800+1.4C_N+P_N<39680.
$$

But $0.1x\ge40000$. The contradiction in
[Comparison/High](../StandardMapModerateThreshold/Comparison/High.lean)
completes the second half of `loss_control`.

## 7. Positivity and the infimum

For $k\ge1565/\pi$ we have $\pi k\ge1565$ and
$2\pi k+4<(\pi k)^2$. Thus $\log(2\pi k+4)<2\log(\pi k)$, giving
strict positivity of the quantitative bound. The proved inequality
for $(H\,k).\mathrm{toReal}$ implies $H\,k>0$. Hence $1565/\pi$
belongs to the set of positive ray starts defined in
[Statement](../StandardMapModerateThreshold/Statement.lean). Zero is a
lower bound for that set. Applying `csInf_le` to this particular member
yields $k_0\le1565/\pi$ without any assumption about attainment of the
infimum.
