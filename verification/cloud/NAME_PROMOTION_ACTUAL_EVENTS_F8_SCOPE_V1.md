# F8 actual arm event normalization

The additive 122-line module `AguaLArenaNamePromotionActualEvents.v` contains four
proof scripts. A concrete six-comparison lemma distinguishes the name tag words
0,1,2. `pn_arm_typed_path` combines the actual F7 tag/tier/index read events with
the initial NameStores and typed live view. It derives the exact constructor
branch and an actual ready state with unchanged heap and saved input fuel/handle;
its tier/index locals equal the encoded input handle fields. No typed branch or
post-read state is selected by a premise.

The string and number call normalizers consume the appropriate actual F7 branch
trace, recover the actual pre-recursion field reads through F5, and expose the
saved invocation states from F7. The string result retains the original offset,
length and complete StringQuery. The number result retains both the exact word
encoding and `Z.to_nat (U num)=number`, so a later proof cannot silently replace
the original natural payload with a modulo-reduced number. Recursive child and
interner calls are derived events, not assumed semantic endpoints; their return
lists remain unconstrained here until the paired induction/B4 establishes them.

This is a source-only prerequisite, not recursive actual-call correctness or a
kernel acceptance. Its complete 877-module map adds only this source to the
frozen 876-module ActualPost map, retaining all previous rows/order/targets and
the current PersistentOps7c pin. Generated source labels are authenticated using
retained repository snapshots only. No old proof/helper/map is edited, no proof
tool or runtime is invoked, and F9/four-store/full-port flags remain false.
