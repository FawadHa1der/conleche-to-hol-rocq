# Generated checker bindings, persistent strings and name slices

The Linux driver compiled 43 modules and verified 757 successful compiler
receipts for the other modules. The original compiles comprise the 694
fresh promotion modules, 55 modules of the Linux push/writer build and
eight modules from the two name-slice builds. The two targets reach 800
modules with 7,800 project import edges. All four assumption categories
are empty in the recursive kernel check.

The [plan](plan.json), [source pins](pins.json), [driver output](driver.log)
and [complete build archive](build.tar.gz) record the run. The archive was
compared against the original directory. The SHA-256 of the kernel receipt
is `dd7d71a6e0c2ff89690147193a6f54242c1eefa2cf7433d27e6440ab6fff82c8`.

## Checked statements

- [checker_pi_nstr_success](../../../../rocq/AguaLCheckerPersistentString.v)
  discharges nine function lookups and both handle bases for the generated
  1,819-declaration L program. It retains the initial invariant, persistent
  parent, physical store, pool, slice and query premises, and successful
  finite execution. The result includes persistent interning and restoration
  of the scratch flag.
- [checker_persistent_name_slice](../../../../rocq/AguaLCheckerPersistentNameSlice.v)
  derives execution and a frame for the name store. Each copied source
  and destination word decodes after execution to the original canonical
  name. The proof assumes live persistent handles in the source, typed
  store and rank invariants, numeric fit, capacity, source range and fuel.
  It supplies the function bindings and the execution itself.

The two results concern the L interpreter. Recursive promotion of scratch
handles, the reset theorem, general allocation, final application semantics
and the native execution chain remain separate. The result does not
increase historical accepted counts. `full_port_complete=false`.

Independent review rechecked the 49 commands, all 757 original compiler
receipts, 7,266 origin file hashes and 9,733 library hashes. Both target
logs report a closed global context. The kernel's 1,607 inputs comprise
the 800 source/object pairs and seven local build controls.
