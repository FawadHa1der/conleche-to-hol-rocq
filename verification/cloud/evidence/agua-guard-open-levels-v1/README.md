# Level comparison while scratch is open

These ten drafts address the fallback in the theorem guard.
The [plan](delta.json) selects 3,122 modules and 36,352 direct imports,
including 18 existing modules outside the
[recursive request](../agua-linked-audit-v1/README.md). It uses the
[request base](../agua-elf-request-rows-v1/plan.json).

The open comparison induction uses the successor substitution branch.
It needs reflection of universal zero even if some parameter handles
are left untouched. This avoids a closed scratch assumption and leaves
the original closed comparison lemmas intact. GuardOpen applies the
induction to the actual checker.

The cache-hit case still needs concrete comparison witnesses for
positive reachable entries. These require matching readbacks and graph
extension. They do not impose any order on the calls. The physical zero
pin, growth, initialization, writes, rehashing, semantic predicates and
worker relation remain obligations. The final draft applies this
criterion inside the staged theorem guard.

This is a static selection, pending compilation and recursive checking.
`full_port_complete=false`.
