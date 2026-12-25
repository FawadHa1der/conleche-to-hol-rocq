# Rounds add and depths take the maximum

Take a list of names followed by one more named application.
Each prefix name must look up a parameter-free definition
whose value is a lambda returning variable zero under h metadata
nodes. The number h can differ at each occurrence. A prefix name
can occur more than once. The next application must look up an
ordinary parameter-free definition or assumption of the shape
[HeadStep.row](../head/HeadStep.v). Its arguments, body if present,
and further execution are arbitrary.

[Series.rounds](Series.v) proves the following equation for either
reduction mode. Write f for the **predecessor** depth supplied to
`step` and m for the available rounds. With r prefix names, compare f
with the maximum of the r numbers h+2, using zero for an empty list.

* Below the maximum the answer is out of fuel.
* Otherwise resume on the next named application with m−r rounds
  (truncated at zero) and **the original f**. This preserves even
  errors, native interruptions and timeouts in that continuation.

[Budget.inside](Budget.v) accounts for the metadata while rebuilding
the inner expression. For a named application the head lookup needs
two more depth units. Once that lookup succeeds the core result is
the same application as before, so the rest of the beta round has
the original callbacks. No extra round is inserted. Every prefix
call sees an application and cannot trigger a bare-constant hook.

If the last name is a terminal, the final payload is safe from the
native hook and the public support preflight passes,
[Series.accepts](Series.v) gives an exact test. The prefix length
must be strictly less than the normal round limit, public fuel must
be at least 2, and each h+3 must fit in that fuel.

[Examples](Examples.v) checks one public batch and four typed
expressions. For depths 1,2,3 or 3,2,1 the smallest fuel is 6
and the least round count at that depth is 4. Depth 3 alone
also needs fuel 6 and only two rounds. Subtracting each h from
the depth available for every later call gives the wrong answer.

This handles a nonempty suffix with a known next row. For the
separate case of projection directly onto a local program see
[Metadata](../live/Metadata.v). The direct depth proofs import
no Joint, Bridge, Count or Live libraries. See [REPLAY](../REPLAY.md).
