# Error codes in the original checker program

The [source plan](plan.json) keeps all 1,333 entries from the
[loaded checker](../agua-loaded-elf-driver-v6/README.md) and adds four
modules. The three targets have 1,337 modules and 18,334 imports.
This is a source and data checkpoint. Compilation, assumption checks
and recursive checking of the four new modules are pending.

## What each check establishes

* [AguaLAbortSites](../../../../rocq/AguaLAbortSites.v) checks literal
  aborts and call targets. Its proposed proof propagates the selected
  predicate through all 17 statement forms and fuel recursion. The
  predicate need only hold for functions in the selected closed set.
* [AguaLNoVerdict](../../../../rocq/AguaLNoVerdict.v) applies that argument
  to the upstream [no-verdict test](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/L/ErrSpec.lean#L230-L260).
  A missing function is allowed because the error carries code zero.
  The target covers failed invocations and calls starting at any heap
  and fuel.
* [AguaLDriverAbortClass](../../../../rocq/AguaLDriverAbortClass.v)
  uses all names. Given a checker return with RDX equal to two, the
  target relates the low two bits of RAX to the table entry indexed by
  RAX shifted right by two. For nonzero tags it also identifies the
  original phased abort with the exact RAX word. The program check
  covers both dispatch branches. A class of one or two still requires
  a proof of the corresponding upstream rejection or decline.

## Static checks

The [seven tests and site inspection](data.log) passed on the pinned
checkout. The [transcribed lists](../../../../rocq/AguaLCheckerVerdictData.v)
contain all 1,520 names from NoVerdictFns.lean and the tags of all 159
reasons plus index zero. All 159 numeric codes agree with Reasons.lean.
The 1,819 functions contain 1,866 literal aborts using 149 distinct words.
The subset has 3,990 calls within the subset and 1,480 aborts of class
zero. These counts describe source sites, regardless of reachability.

With the generated source parts restored, run from the repository root

```sh
cd verification/cloud
python3 -B checker_verdict_data.py --check
python3 -B -m unittest -v test_checker_verdict_data
python3 -B evidence/agua-elf-abort-classes-v1/inspect_sites.py
```

`full_port_complete=false`.
