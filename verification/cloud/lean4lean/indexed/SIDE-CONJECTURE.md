# A symbolic approach for three or more outside variables

**Historical proposal.** [The general solution](MANY.md) proves the
predicted bound with a different guard. [ManySpectrum](ManySpectrum.v)
contains the joint characterization. The following proposal records
the earlier state of the problem.

This is a proof proposal. [SideCost.hierarchy](SideCost.v) covers
k=2. The [larger experiments](many-sides.mjs) cover finite boxes at
k=3 and k=4. None of the symbolic claims below has a general
kernel replay yet.

Set h=1, U=k+2, b=U+1 and c=U+2. Write M for the marker, T for
the signal, Y and Z for the first two outside variables, and W
for all remaining outside variables. The two orientations swap
Y and Z. The aim is to force A+3 = (k+1)·2^k+2 queries for two
rounds with D≥c. The existing [upper bound](PhaseDeep.v) attains
this at height D+2.

## A candidate normal form for the reference

Start with one orientation. Give the free axis Y the guarded
price Y+c. Expose T when M is positive. Include the singleton M
at M+2 and each support S omitting Y but containing some other
outside coordinate at max(S)+|S|+1, enabled when every coordinate
of S is positive. In the syntax, apply imax to T first if present,
then the other guards in descending index order. Add floor b at
M, floor c at Z and floor c on the joint T,Z face. For each
nonsignal coordinate X other than Y, include

    imax (imax (max(Y,T,X)+c) Y) X.

The order matters. A large T must not leak onto the free Y line
through an unfinished sequence of guards. The largest support
used for a price has size U−1. Its offset is therefore at most U,
and the entire construction fits depth c.

The following cases should eliminate the need for a larger grid.

| Positive coordinates | Proposed reference value |
|---|---|
| Y and some X other than Y,T | c plus the largest coordinate |
| Y with all other nonsignal coordinates zero | Y+c |
| No positive nonsignal coordinate | 0 |
| M positive and all outside coordinates zero | max(b,M+2,T) |
| Y zero and a remaining outside coordinate positive | max of the full active support price and the applicable floors |

In the last row, the full active support includes T if positive.
Every proper enabled subset has at most its peak and a strictly
smaller offset. Any partially enabled imax term returns at most
the overall peak. Consequently lowering one particular winner
charge by one can affect only the exact active support and requires
a strict winner there. This is the key lemma to prove first for
the arbitrary-width syntax.

## Constructing the pairs

There is one pair per winner above, including M alone. Its right
member is the reference. Its left member lowers that single
coordinate charge by one. The proposed high crossing sets the
winner to c−|S|, all other coordinates of S to one and everything
else to zero. The reference then costs c+1 while its edit costs c.
For the singleton M this choice is c−1. The point M=1 pays the
lower cut b and the Y line pays every cut above c.

Add five distinctions. A discounted winner in this table means
the same unit reduction as in the ordinary winner pairs. All
unmentioned floors and guards keep their reference values.

| Pair | Change on both sides | Difference between sides |
|---|---|---|
| Origin | Discount M on Z,M | Raise the right side to at least one |
| Marker price | Discount M on Z,M | Raise M floor from b on the left to c on the right |
| Signal release | None | Drop the standalone M guard on T on the left |
| Low Z | Discount Z alone and set M floor to c | Z floor b on the left, c on the right |
| Low T,Z | Discount Z on T,Z, set M floor to c and remove the singleton Z floor | Joint T,Z floor b on the left, c on the right |

The conjectured missed cuts on the right are zero for origin, c
for signal release and b for the other three. For low T,Z the
absence of a Z floor alone is harmless on Z alone, because the
ordinary Z price still matches the public exterior charge. Use
T=Z=1 for the low crossing. The high crossing still comes from
the discounted winner.

## Two inequalities to prove separately

**Separation within one orientation.** Distinct winning edits need
different support or different strict winners. A change to one of
the low floors requires a left answer at most b. Low Z requires
Z active with M and T absent. Low T,Z requires both T and Z
active with M absent. Marker price requires M active and Z absent.
Check that each of those floor changes excludes any simultaneous
winner change, including on faces containing W. Signal release
requires the isolated marker face with T above its other charges.
The origin change requires every nonsignal coordinate to vanish.

**Removal by a first query.** Count pairs whenever at least one
member differs from its orientation's reference. The
[full-marker restriction](PhasePrice.v) leaves M zero or an
isolated marker with sufficiently high T. In the latter case
expect only signal release to differ in each orientation. For M
zero, partition the argument as follows.

* Both Y and Z positive give no losses by the tall guards.
* Both zero leave the origin if W is absent, or at most one
  ordinary winner per orientation on the W face.
* For positive Z and zero Y, the swapped orientation is protected
  by its free Y line or a tall guard. On the original orientation
  a high winner can remove one pair. Only the low Z and low T,Z
  modifications should need extra accounting. When the singleton
  Z price is small, both low pairs may depart together, but the
  ordinary reference floor then prevents a simultaneous high
  winner change. Check the cases T zero, T positive and extra
  variables in W explicitly. Exchange Y and Z for the other case.

The distinction matters. The two low pairs can leave the same
reference branch together even though a single query cannot
separate both. If the combined removal bound is two, the same
count as [SideWeight](SideWeight.v) gives the full lower bound.
A failure of either inequality should be recorded with the exact
support and both replies before changing the candidate family.
