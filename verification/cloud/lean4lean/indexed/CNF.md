# Rank two can encode Boolean satisfiability

For one named dependent recursor, make rank one hold independently
of a Boolean formula F. Give the selector input level **no successors**
and put just one successor, applied to zero, in the motive level.

[SharedSAT](SharedSAT.v) proves that the following statements are
equivalent for the resulting well-scoped block.

* F has a satisfying Boolean assignment.
* The selectors agree at rank two.
* Every legal equality judgment with zero universe parameters holds.
* Every legal equality judgment at every universe arity holds.
* Weak-head reduction with empty patterns preserves typing in
  well-formed contexts.

The last property follows from the [program preservation result](SharedProgram.v).
When it holds here, the reason is total collapse. All instances,
including unsatisfiable ones, support universal labelled arrow-tree
typing and **fail** `DefEqInjectivity`. In the unsatisfiable case the
numerical spectrum stops exactly at one.

This is a reduction to the particular **declarative** LeanPort
histories of [SharedDecl](SharedDecl.v). It establishes no complexity
bound for checking ordinary Lean inputs. No executable admission of
the constructed recursor is assumed or claimed.

## Encoding

Let F be a list of clauses over d Boolean variables. Each clause is
a list of signed literal indices below d. Empty lists, repeated literals
and tautologies are allowed. Use 1 + 2d universe parameters. Parameter
zero is the signal t. For variable i, use two levels pᵢ and nᵢ for
its positive and negative occurrences. Define

    imax(x,y) = 0 if y = 0, otherwise max(x,y)
    penalty(i) = max(pᵢ, nᵢ, imax(imax(t,pᵢ), nᵢ))
    input = max over all penalties, starting at 0

A clause level C is the maximum of the slots for its literals, starting
at zero. The output passes the signal through all clause guards.

    gates([]) = t
    gates(C :: rest) = imax(gates(rest), C)
    output = max(1, gates(F))

The pair of level expressions has exactly
`5 + 10d + 2 × (number of clauses + number of literal occurrences)`
constructor nodes by [SharedSAT.size](SharedSAT.v). This count treats
a parameter index as a node label. Unused variables still contribute
to d. Both expressions are well scoped at the specified arity.

## The two directions

An all-zero valuation crosses cut zero because of the output floor.
Suppose some valuation crosses cut one. The output exceeds one and
the input is at most one. Each clause maximum is bounded by the
input. A zero guard would erase the signal and no later guard could
restore a value larger than the input. Therefore **every clause has a
positive slot and the signal exceeds the input**. If both slots of
one variable were positive, its penalty would already include the
signal. Decode a variable as true precisely when its positive slot
is positive. A positive negative slot then forces false. This satisfies
all clauses, even if some unused variables have neither slot enabled.
See [SharedCNF.gates_high and extract](SharedCNF.v).

Conversely, set the true slot of each pair to one and the other to
zero according to any satisfying assignment. The input stays at most
one. The signal survives every clause, so t = b + 1 crosses every
cut b ≥ 1. Taking t = 3 gives output greater than input plus the
output depth, establishing [escape](SHARED.md). The checked spectrum
theorems yield the stated equivalences. For instance, the contradictory
pair of unit clauses x and ¬x cannot pass the signal at cut one.
Enabling both polarities also puts that signal into the input.

## Computational interpretation and limits

The checked reduction supplies a linear constructor count for a dense
variable list. In an ordinary finite encoding one can first renumber
the variables consecutively. At the level of algorithms, the
[finite search proof](SharedSearch.v) also suggests small positive
certificates. Give a row and valuation for each cut from zero to H,
then one for escape. Coordinates never need exceed the sum of the
two depths plus two for escape, or b + 1 for cut b. Evaluating the
supplied rows checks a certificate without enumerating all grids.
The syntax reduction, bounds and semantic equivalences are proved
in Rocq. This project does not formalize a machine cost model, a
bit-complexity theorem or a lower bound on running time.

[cnf.mjs](cnf.mjs) is a separate finite experiment. It exhausts
the 65,536 sets of clauses over two variables, using one bit per
literal inside a clause and one bit per clause inside a formula.
It compares four ordinary truth assignments with independent level
calculations on the full grids for cuts zero and one and escape.
Across 85,131,264 formula–valuation evaluations, the first cut always
passed. Both the second cut and escape agreed with satisfiability.

| Satisfying assignments | Formula sets |
|---:|---:|
| 0 | 53,376 |
| 1 | 8,704 |
| 2 | 2,816 |
| 3 | 512 |
| 4 | 128 |

Use `node indexed/cnf.mjs --check` for these counts. See
[the replay guide](REPLAY.md) for kernel verification.
