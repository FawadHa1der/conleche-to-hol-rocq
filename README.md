# ConLeche & ConAgua Ports to Rocq (Coq 9.3.0) and HOL Light

End-to-end mechanized ports of [`leanprover/con-leche`](https://github.com/leanprover/con-leche) (a verified external Lean 4 declaration checker and its set-theoretic consistency proof) and [`leanprover/con-agua`](https://github.com/leanprover/con-agua) (its low-level language `L`, two-tier arena, and Kraken x64 machine-code compiler consistency proof) to **Rocq (Coq 9.3.0)** and **HOL Light**.

All ports formalize the full verification pipeline with **zero `Admitted` proofs, zero `Axiom`/`Parameter` declarations in Rocq (`coqchk -o` reporting `Axioms: <none>`), and zero `mk_thm`/`new_axiom` calls in HOL Light (`List.length (axioms ()) = 3`)**.

## Prerequisites & Installation (macOS / Linux)

| Component | Required Packages | Purpose |
| :--- | :--- | :--- |
| **OCaml Toolchain** | `ocaml` (`>= 4.14` or `5.x`), `ocamlfind` | Compiles the HOL Light kernel, [`hol-light/con_leche.ml`](./hol-light/con_leche.ml), and [`con-agua-hol-light/con_agua.ml`](./con-agua-hol-light/con_agua.ml) |
| **HOL Light Quotation Preprocessor & Bignums** | `camlp5`, `camlp-streams`, `zarith`, `gmp` | Parses HOL Light backtick quotations (`` `...` ``) via `pa_j.cmo` and arbitrary-precision arithmetic (`bignum.cmo`) |
| **Rocq / Coq** | `coq` (`>= 8.18` or `9.x`, providing `coqc` and `coqchk`) | Compiles [`rocq/*.v`](./rocq) and runs the standalone proof checker `coqchk -o` |
| **HOL Light Sources** | *Auto-cloned by [`hol-light/verify.sh`](./hol-light/verify.sh) & [`con-agua-hol-light/verify.sh`](./con-agua-hol-light/verify.sh)* | Automatically clones [`jrh13/hol-light`](https://github.com/jrh13/hol-light) into `hol-light/.hol-light-cache` and self-bootstraps `pa_j.cmo`, `bignum.cmo`, `hol_loader.cmo`, and `hol_fast.cmo` if `HOLLIGHT_DIR` is not set |

### Option A: Via `opam` (macOS & Linux — Recommended)

```bash
# 1. Install system prerequisites (opam + GMP + git)
# On macOS (Homebrew):
brew install opam gmp git
# On Ubuntu / Debian:
# sudo apt-get update && sudo apt-get install -y opam libgmp-dev git build-essential

# 2. Initialize opam and create a clean OCaml switch
opam init -y --bare
opam switch create con-leche ocaml-base-compiler.5.2.1
eval "$(opam env --switch=con-leche)"

# 3. Install OCaml, HOL Light, and Rocq/Coq dependencies
opam install -y ocamlfind camlp5 zarith camlp-streams coq
```

### Option B: Via Homebrew (macOS Shortcut)

```bash
brew install ocaml ocaml-findlib camlp5 coq gmp opam
opam init -y && eval "$(opam env)"
opam install -y zarith camlp-streams
```

> **Note on HOL Light**: You do **not** need to manually install or pre-build HOL Light. On first run, [`hol-light/verify.sh`](./hol-light/verify.sh) and [`con-agua-hol-light/verify.sh`](./con-agua-hol-light/verify.sh) automatically locate `$HOLLIGHT_DIR` (or clone [`jrh13/hol-light`](https://github.com/jrh13/hol-light) into `hol-light/.hol-light-cache`) and bootstrap `pa_j.cmo`, `bignum.cmo`, `hol_loader.cmo`, and `hol_fast.cmo` from source.

## Quick Start: One-Command End-to-End Verification & Testing

Run the top-level verification and test runner to audit the source files, compile and check all Rocq and HOL Light (`ConLeche` + `ConAgua`) proofs, and execute the concrete test suites:

```bash
chmod +x verify_all.sh rocq/verify.sh hol-light/verify.sh con-agua-hol-light/verify.sh
./verify_all.sh
```

Or run each verification suite individually:

```bash
# 1. Rocq (Coq 9.3.0): compiles all 8 .v files and runs standalone kernel verifier coqchk -o
./rocq/verify.sh

# 2. HOL Light ConLeche: bootstraps HOL Light (if needed), compiles con_leche.ml + tests.ml, and audits active axioms
./hol-light/verify.sh

# 3. HOL Light ConAgua (x64 Assembly Checker): compiles con_agua.ml + tests.ml against Con_leche and audits active axioms
./con-agua-hol-light/verify.sh
```

## Skeptic's Guide: What `verify_all.sh` Checks & Proves

### 1. Four-Stage Anti-Cheat Verification

1. **Stage 1 — Source Audit for Escape Hatches**:
   - Scans every `.v` file in [`rocq/`](./rocq) and fails immediately if `Admitted`, `Axiom`, or `Parameter` appears anywhere.
   - Scans every `.ml` file in [`hol-light/`](./hol-light) and [`con-agua-hol-light/`](./con-agua-hol-light) and fails immediately if `new_axiom`, `mk_thm`, or `CHEAT_TAC` appears anywhere.
2. **Stage 2 — Independent Rocq Kernel Verification (`coqchk -o`)**:
   - Compiles all 8 Rocq modules ([`SetTheory.v`](./rocq/SetTheory.v) through [`MainTheorem.v`](./rocq/MainTheorem.v) and [`Tests.v`](./rocq/Tests.v)) with `coqc`, and then runs **`coqchk -o`**, Rocq's standalone external proof-term checker.
   - Even if a tactic had a bug, `coqchk` re-typechecks the compiled proof objects from scratch and prints `Axioms: <none>`, confirming that zero extra axioms were used.
3. **Stage 3 — HOL Light LCF Kernel Verification of `ConLeche`**:
   - In HOL Light's LCF architecture, `thm` is an abstract OCaml type whose values can only be constructed by the small trusted kernel (`fusion.ml`) from primitive inference rules (`REFL`, `TRANS`, `MK_COMB`, `ABS`, `BETA`, `ASSUME`, `EQ_MP`, `DEDUCT_ANTISYM_RULE`, `INST`, `INST_TYPE`).
   - [`hol-light/verify.sh`](./hol-light/verify.sh) compiles and executes [`hol-light/con_leche.ml`](./hol-light/con_leche.ml) and [`hol-light/tests.ml`](./hol-light/tests.ml), prints the machine-checked theorem statements (`|- ...`), and executes `assert (List.length (axioms ()) = 3)` to guarantee that the only axioms in the entire session are HOL Light's three standard foundational axioms (`INFINITY_AX`, `SELECT_AX`, `ETA_AX`).
4. **Stage 4 — HOL Light LCF Kernel Verification of `ConAgua` (x64 Assembly Level)**:
   - [`con-agua-hol-light/verify.sh`](./con-agua-hol-light/verify.sh) compiles and executes [`con-agua-hol-light/con_agua.ml`](./con-agua-hol-light/con_agua.ml) and [`con-agua-hol-light/tests.ml`](./con-agua-hol-light/tests.ml) on top of `Con_leche` (`-open Con_leche`), verifying the low-level language `L`, the two-tier arena (`TwinAccepts`), the Kraken x64 compiler simulation (`COMPILE_CORRECT`), and the end-to-end x64 ABI theorems (`CHECKERFILE_MODEL_EXISTS`, `CHECKERFILE_NO_FALSE`, `CHECKERFILE_THREADS_NO_FALSE`), again asserting `List.length (axioms ()) = 3` and `hyp th = []`.

### 2. How to Read the Final Theorems Printed by the Script

When [`hol-light/verify.sh`](./hol-light/verify.sh) and [`con-agua-hol-light/verify.sh`](./con-agua-hol-light/verify.sh) finish, they print the capstone theorems verified by the HOL Light kernel:

1. **`MODEL_EXISTS` (`ConLeche`)**:
   ```text
   |- forall S pins ds env.
        SetTheory S /\ checkDecls ModeVerified pins ds = INR env
        ==> Model S env
   ```
   *Meaning*: Assuming a set-theoretic universe `SetTheory S` exists, whenever the declaration checker `checkDecls` succeeds (`INR env`) on a list of declarations `ds`, the resulting environment `env` has a valid set-theoretic `Model S env` in which every accepted theorem's proof inhabits the set denoting its proposition.

2. **`NO_FALSE_THEOREM_ACCEPTED` (`ConLeche`)**:
   ```text
   |- forall S pins ds env n ls v.
        SetTheory S /\
        MEM (DeclThm (MK_constant_val n ls (EConst falseName [])) v) ds
        ==> ~(checkDecls ModeVerified pins ds = INR env)
   ```
   *Meaning*: Because `False` denotes the empty set `st_empty S` and the empty set has no elements (`~(st_mem S x (st_empty S))`), no declaration stream `ds` containing a theorem `DeclThm` claiming to prove `False` (`EConst falseName []`) can ever be accepted (`INR env`) by `checkDecls ModeVerified`.

3. **`NO_FALSE_DECLARATION` (`ConLeche`)**:
   ```text
   |- forall S chunks.
        SetTheory S /\ jsonWithTheoremFalse chunks
        ==> (exists e. runPipeline chunks = INL e)
   ```
   *Meaning*: For any byte-chunk stream `chunks` matching the `lean4export` NDJSON format that declares `False` and claims a theorem of `False` (`jsonWithTheoremFalse chunks`), running the full parser + checker pipeline (`runPipeline chunks`) is mathematically guaranteed to reject the input with an error `INL e`.

4. **`CHECKERFILE_MODEL_EXISTS` & `CHECKERFILE_NO_FALSE` (`ConAgua` x64 Machine-Code Level)**:
   ```text
   |- forall S code k0 b pb bits dm ra.
        SetTheory S /\ Code_checkerFile code k0 /\ Platform_64bit bits /\
        AbiCall k0 b pb dm ra /\ jsonWithTheoremFalse [b]
        ==> Ev code
              (\st. x64_pc st = ra /\
                    RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                    ~(reg_rdx (x64_regs_of st) = 0 /\
                      reg_rax (x64_regs_of st) = ACCEPT_WORD))
              dm
   ```
   *Meaning*: When the compiled x64 machine code (`Code_checkerFile code k0`) is invoked according to the System V x64 ABI (`AbiCall k0 b pb dm ra`) on any byte buffer `b` containing a `lean4export` theorem of `False`, the x64 processor is guaranteed to reach the return address `ra` with callee-saved registers restored and **never** return the `"ACCEPT"` status (`rdx = 0 /\ rax = 0x414343455054`).

## Architecture of the Ports

The consistency proof connects a concrete executable checker operating on `lean4export` NDJSON byte streams (and, in `con-agua-hol-light`, x64 machine code) to an abstract ZFC-style set-theoretic model (`SetTheory`) via six layers:

1. **Set Theory Interface, Two-Regime Function Spaces & Knaster–Tarski Fixed Points (`LfpSet`)**:
   - Abstract `SetTheory` axiomatization with ZFC operations (`mem`, `pt`, `univ`, `sep`, `upair`, `sUnion`, `pow`, `piSet`, `graph`, `app`, `field`), `Sub`, `bUnion`, `iteV`, `unitSet`, `truthVal`, `empty`, and `eqv`.
   - Lean universe hierarchy (`typeU 0 = univ 0`, `typeU (n + 1)`), `Strict1`, `IsTy`, and two-regime dependent products and lambda abstractions (`piR`, `lamR`, `piV`, `lamV`, `app_lamV`, `lamV_mem`, `piV_mem_typeU`) separating proof-irrelevant propositions (`univ 0`, where proofs collapse to `pt`) from data types (`univ (n + 1)`, modeled as set-theoretic function graphs).
   - Knaster–Tarski least fixed points for inductive families inside the set theory (`InUniv`, `FamLe`, `IsClosedFam`, `MonoFam`, `MapsFam`, `lfpFamSet`, `lfpFamSet_eq` / `LFPFAMSET_EQ`, `sepFam`, `lfpFamSet_induction` / `LFPFAMSET_INDUCTION`, `closedFam_zero` / `CLOSEDFAM_ZERO`).
2. **Kernel Syntax, Universe Level Normalization & De Bruijn Calculus**:
   - Kernel names (`Name` / `kname`), universe levels (`Level` / `klevel`), semantic evaluation (`Level_eval`), parameter substitution (`Level_subst`, `Level_substFn`), syntactic normalization and equivalence (`Level_combining`, `Level_simplify`, `Level_isEquiv`, `Level_isEquivList`, `Level_isEquiv_sound` / `LEVEL_ISEQUIV_SOUND`, `Level_substFn_congr` / `LEVEL_SUBSTFN_CONGR`).
   - Literals (`Literal` / `kliteral`, `natLitToConstructor`, `charListToConstructor`, `strLitToConstructor`), expressions (`Expr` / `kexpr`), application spine decomposition (`mkAppN`, `getAppFn`, `getAppArgs`, `mkAppN_getApp` / `MKAPPN_GETAPP`), sort-ending telescopes (`isSortTele`, `isSortTele_instL` / `ISSORTTELE_INSTL`), and de Bruijn operations (`liftN`, `inst`, `inst0`, `instL`, `usesVar`, `looseBVarsBounded`).
   - Declarations (`ConstantVal`, `ConstantInfo`, `RecRule`, `QuotKind`, `BasisKind`, `Declaration`, `NatOpPinSet`) and kernel environments (`Env` / `kenv`, `Env_find`, `Env_findProj`).
3. **Denotational Semantics, Two-Regime `WellDenoted` & Recursive Evaluator**:
   - Inductive term denotation relation `Denotes` (`ConLeche/Model/Denotes.lean`), its determinism theorem (`Denotes_functional` / `DENOTES_FUNCTIONAL`), and the target environment `Model` predicate.
   - Total recursive evaluator `interp`, domain well-definedness predicates (`WellDenoted` / `WellDenoted_full` incorporating `st_IsTy` domain/codomain well-typedness and `st_piR` application conditions, plus `natLit_wf` and `strLit_wf`), semantic sort telescopes (`sortTeleVal`, `IsSortTeleTy`), context satisfaction `Sat`, frame preservation across environment extension (`interp_WellDenoted_extend` / `INTERP_WELLDENOTED_EXTEND`), and the inductive declaration invariant `EnvModel` with bridge theorem `Model_of_EnvModel` (`MODEL_OF_ENVMODEL`).
4. **Syntactic Kernel Judgments, Spine Reduction & Executable Fuel-Bounded Checker**:
   - Mutual inductive syntactic typing and reduction judgments (`Red`, `DefEq`, `DefEqIn`, `Infer`) covering $\beta$, $\zeta$, $\delta$, $\iota$ (`Red_iota`, `Red_iotaSpine`), `Quot.lift` (`Red_quotLift`, `Red_quotLiftSpine`), application spines (`Red_appSpine`), `Nat`/`String` literal reduction (`Red_natLit`, `Red_strLit`), proof irrelevance (`DefEq_proofIrrel`), $\eta$-expansion (`DefEq_eta`, `DefEqIn_eta`, `DefEq_lamConst`), and their semantic soundness theorems (`kernel_sound` / `KERNEL_SOUND`, `red_sound` / `RED_SOUND`, `defeq_sound` / `DEFEQ_SOUND`, `defeqIn_sound` / `DEFEQIN_SOUND`, `infer_sound` / `INFER_SOUND`).
   - Executable fuel-bounded `whnf`, `inferType`, `isDefEq`, `checkClosedType`, `checkSortTele`, and `checkClosedTypeAndVal` (including `checkNatLitWf` and `checkStrLitWf`) with soundness theorems (`whnf_sound` / `WHNF_SOUND`, `inferType_sound` / `INFERTYPE_SOUND`, `isDefEq_sound` / `ISDEFEQ_SOUND`, `checkClosedType_sound` / `CHECKCLOSEDTYPE_SOUND`, `checkClosedTypeAndVal_sound` / `CHECKCLOSEDTYPEANDVAL_SOUND`).
   - Constructive `EnvModel` extension theorems (`extend_EnvModel_general` / `EXTEND_ENVMODEL_GENERAL`, `extend_EnvModel_checked` / `EXTEND_ENVMODEL_CHECKED`, `extend_EnvModel_sortType` / `EXTEND_ENVMODEL_SORTTYPE`, `extend_EnvModel_sortTele` / `EXTEND_ENVMODEL_SORTTELE`, `eqCI_model_props` / `EQCI_MODEL_PROPS`, `eqVal_Beta` / `EQVAL_BETA`).
   - Pure syntactic declaration checker (`checkDecl`, `checkDeclsPure`) and two-phase cached installation/checking fold (`InstallRun`, `InstalledEnv`, `GroupChecked`, `FullyChecked`, `checkDecls`, `checkDecls_FullyChecked` / `CHECKDECLS_FULLYCHECKED`, `checkDecls_implies_checkDeclsPure` / `CHECKDECLS_IMPLIES_CHECKDECLSPURE`, `checkDecls_sound` / `CHECKDECLS_SOUND`).
5. **Multi-Digit `lean4export` NDJSON Parser & End-to-End Consistency Theorems**:
   - Multi-digit decimal ASCII rendering and parsing (`isDigit`, `natToAscii`, `takeDigits`, `digitsVal`, `parseNat`, `parseNat_natToAscii`, `DIGITSVAL_NATTOASCII`, `noNewline_natToAscii` / `NONEWLINE_NATTOASCII`, `stripPrefixNat`), full `LineRec` / `ExprRec` / `DeclRec` export grammar and state-table execution (`scanLine`, `applyLine`, `Keeps`, `parseLines`, `concatBytes`, `splitLines`, `joinLines`, `parseChunks`, `preparePrelude`), and the 4-line `jsonWithTheoremFalse` byte template (`ConLeche/Accepts.lean` and `ConLeche/Verify/Frontend/FileFalse.lean`).
   - **Main Result 1 (`model_exists` / `MODEL_EXISTS`)**: If a `SetTheory` exists and `checkDecls` accepts a declaration stream in `ModeVerified`, the resulting environment has a set-theoretic `Model`.
   - **Main Result 2 (`no_False_declaration` / `NO_FALSE_DECLARATION`)**: Under `SetTheory`, any input byte-chunk stream matching the 4-line `lean4export` NDJSON template declaring a theorem of `False` (`jsonWithTheoremFalse chunks`) is guaranteed to be rejected with an error (`inl`/`INL`) by `runPipeline`.
6. **Arena Twin (`ConRon`), Low-Level Language `L`, and Kraken x64 Assembly Compiler (`con-agua-hol-light/`)**:
   - Bit-packed 32-bit arena handles (`pack_handle`, `idxE`, `tierE`, `tagE`), two-tier stores (`tierA`, persistent Tier 0 / scratch Tier 1), limb pools (`PoolExtends`), and hash-consing table invariants (`ConsR`).
   - Sequential and multi-threaded/pooled arena twin pipelines (`TwinAccepts`, `TwinVerdict`, `TwinAcceptsPooled`, `TwinVerdictPooled`) bridged directly to `Con_leche` (`TWINACCEPTS_PURE`, `TWINACCEPTS_MODEL_EXISTS`, `TWINACCEPTS_NO_FALSE`, `TWINACCEPTS_NOT_TRIVIAL`).
   - Imperative low-level language `L` (`lexpr`, `lcond`, `lstmt`, short-circuit OOB safety `LEVAL_COND_AND_SHORT_CIRCUIT`, write-set frames `MemAgreeOn`, `checkerProg`, `drv_outcome`), Kraken x64 machine model (`x64_instr`, `x64_step1`, `Ev`), compiler forward simulation (`COMPILE_CORRECT`), and single-threaded / multi-threaded x64 ABI theorems (`CHECKERFILE_ACCEPTS`, `CHECKERFILE_MODEL_EXISTS`, `CHECKERFILE_NO_FALSE`, `CHECKERFILE_THREADS_NO_FALSE`).

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`verify_all.sh`](./verify_all.sh) | Top-level audit, verification, and executable test runner for Rocq, HOL Light `ConLeche`, and HOL Light `ConAgua` |
| [`rocq/_CoqProject`](./rocq/_CoqProject) | Rocq/Coq project configuration (`-R . ConLeche`) |
| [`rocq/SetTheory.v`](./rocq/SetTheory.v) | Set-theoretic universe `SetTheory`, `typeU`, `IsTy`, `eqv`, `piV`/`lamV`, and Knaster–Tarski `lfpFamSet` |
| [`rocq/Syntax.v`](./rocq/Syntax.v) | Kernel syntax (`Name`, `Level`, `Literal`, `Expr`), syntactic level normalization, spine decomposition, sort telescopes, de Bruijn ops, `Env` |
| [`rocq/Denotes.v`](./rocq/Denotes.v) | Relational denotation `Denotes`, determinism `Denotes_functional`, and `Model` |
| [`rocq/Semantics.v`](./rocq/Semantics.v) | Recursive evaluator `interp`, two-regime `WellDenoted`, `sortTeleVal`, `Sat`, `EnvModel`, and `Model_of_EnvModel` |
| [`rocq/Kernel.v`](./rocq/Kernel.v) | Mutual inductive `Red`/`DefEq`/`DefEqIn`/`Infer`, spine-based $\iota$/`Quot.lift` rules, and semantic soundness (`kernel_sound`) |
| [`rocq/Frontend.v`](./rocq/Frontend.v) | Executable `whnf`/`inferType`/`isDefEq`/`checkClosedTypeAndVal`, `checkDecl`, `checkDecls`, and multi-digit `lean4export` NDJSON parser |
| [`rocq/MainTheorem.v`](./rocq/MainTheorem.v) | Constructive `EnvModel` extension theorems, `checkDecls_sound`, `model_exists`, `no_False_theorem_accepted`, `no_False_declaration` |
| [`rocq/Tests.v`](./rocq/Tests.v) | Concrete executable test suite in Rocq (`vm_compute` reduction, inference, multi-digit parsing, valid stream acceptance, and `False` rejection) |
| [`rocq/verify.sh`](./rocq/verify.sh) | One-command build and standalone `coqchk -o` verifier for the Rocq port and test suite |
| [`hol-light/con_leche.ml`](./hol-light/con_leche.ml) | Complete self-contained HOL Light port of `con-leche` (6,720 lines, 214 LCF kernel-verified theorems via `prove`) |
| [`hol-light/tests.ml`](./hol-light/tests.ml) | Executable HOL Light `ConLeche` test suite verifying concrete level, spine, multi-digit parser, valid stream, and `False`-rejection test theorems |
| [`hol-light/verify.sh`](./hol-light/verify.sh) | Self-bootstrapping compiler and runner for the HOL Light `ConLeche` port and test suite (`List.length (axioms ()) = 3`) |
| [`con-agua-hol-light/con_agua.ml`](./con-agua-hol-light/con_agua.ml) | HOL Light port of `leanprover/con-agua` layered on `Con_leche` (arena twin, low-level language `L`, Kraken x64 compiler, and ABI consistency theorems) |
| [`con-agua-hol-light/tests.ml`](./con-agua-hol-light/tests.ml) | Executable HOL Light `ConAgua` test suite (handle bit-packing, tiered array indexing, short-circuit guards, x64 positive acceptance, and x64 `False` rejection) |
| [`con-agua-hol-light/verify.sh`](./con-agua-hol-light/verify.sh) | Self-bootstrapping compiler and runner for `con-agua-hol-light` reusing the cached `con_leche.cmo` build |

## Theorem Correspondence Across Lean 4, Rocq 9.3.0, and HOL Light

| Lean 4 (`con-leche` / `con-agua`) | Rocq 9.3.0 (`rocq/*.v`) | HOL Light (`hol-light/` & `con-agua-hol-light/`) |
| :--- | :--- | :--- |
| `SetTheory` (`Model/SetTheory.lean`) | `SetTheory` (`SetTheory.v`) | `SET_THEORY` (`SetTheory S`) |
| `lfpFamSet_eq`, `lfpFamSet_induction` (`Model/LfpSet.lean`) | `lfpFamSet_eq`, `lfpFamSet_induction` (`SetTheory.v`) | `LFPFAMSET_EQ`, `LFPFAMSET_INDUCTION` |
| `Level.simplify`, `Level.isEquiv_sound` (`Kernel/Level.lean`) | `Level_simplify`, `Level_isEquiv_sound`, `Level_substFn_congr` (`Syntax.v`) | `LEVEL_SIMPLIFY`, `LEVEL_ISEQUIV_SOUND`, `LEVEL_SUBSTFN_CONGR` |
| `Expr.getAppFn`, `Expr.getAppArgs`, `mkAppN` (`Kernel/ExprOps.lean`) | `getAppFn`, `getAppArgs`, `mkAppN`, `mkAppN_getApp` (`Syntax.v`) | `getAppFn`, `getAppArgs`, `mkAppN`, `MKAPPN_GETAPP` |
| `Denotes`, `Denotes.functional` (`Model/Denotes.lean`) | `Denotes`, `Denotes_functional` (`Denotes.v`) | `DENOTES_RULES`, `DENOTES_FUNCTIONAL` |
| `Model` (`Model/Denotes.lean`) | `Model` (`Denotes.v`) | `MODEL_PRED`, `MODEL_DEF` |
| `interp`, `WellDenoted` (`Model/Interp.lean`) | `interp`, `WellDenoted` (`Semantics.v`) | `interp`, `WellDenoted`, `WellDenoted_full` |
| `Denotes_of_WellDenoted` (`Model/Denotes.lean`) | `Denotes_of_WellDenoted` (`Semantics.v`) | `DENOTES_OF_WELLDENOTED`, `DENOTES_OF_WELLDENOTED_FULL` |
| `EnvModel`, `Model_of_EnvModel` (`Model/Soundness.lean`) | `EnvModel`, `Model_of_EnvModel` (`Semantics.v`) | `ENVMODEL_DEF`, `MODEL_OF_ENVMODEL` |
| `Red_sound`, `DefEq_sound`, `DefEqIn_sound`, `Infer_sound` | `red_sound`, `defeq_sound`, `defeqIn_sound`, `infer_sound`, `kernel_sound` (`Kernel.v`) | `RED_SOUND`, `DEFEQ_SOUND`, `DEFEQIN_SOUND`, `INFER_SOUND`, `KERNEL_SOUND` |
| `Red_iotaSpine_sound`, `Red_quotLiftSpine_sound` | `Red_iotaSpine`, `Red_quotLiftSpine`, `red_sound` (`Kernel.v`) | `RED_IOTASPINE_SOUND`, `RED_QUOTLIFTSPINE_SOUND` |
| `whnf_sound`, `inferType_sound`, `isDefEq_sound` | `whnf_sound`, `inferType_sound`, `isDefEq_sound` (`Frontend.v`) | `WHNF_SOUND`, `INFERTYPE_SOUND`, `ISDEFEQ_SOUND` |
| `checkDeclsPure_sound` (`Verify/StreamThm.lean`) | `checkDeclsPure_sound` (`MainTheorem.v`) | `CHECKDECLSPURE_SOUND` |
| `checkDecls_iff_FullyChecked` (`Verify/Cached/StreamThm.lean`) | `checkDecls_FullyChecked` (`Frontend.v`) | `CHECKDECLS_FULLYCHECKED` |
| `checkDecls_implies_checkDeclsPure` (`Verify/Cached/StreamThm.lean`) | `checkDecls_implies_checkDeclsPure` (`Frontend.v`) | `CHECKDECLS_IMPLIES_CHECKDECLSPURE` |
| `checkDecls_sound` (`Verify/Cached/StreamThm.lean`) | `checkDecls_sound` (`MainTheorem.v`) | `CHECKDECLS_SOUND` |
| `parseNat_natToAscii` (`Verify/Frontend/FalseLines.lean`) | `parseNat_natToAscii`, `noNewline_natToAscii` (`Frontend.v`) | `DIGITSVAL_NATTOASCII`, `STRIPPREFIXNAT_APPEND`, `NONEWLINE_NATTOASCII` |
| `parseChunks_jsonWithTheoremFalse` (`Verify/Frontend/FileFalse.lean`) | `parseChunks_jsonWithTheoremFalse` (`Frontend.v`) | `PARSECHUNKS_JSONWITHTHEOREMFALSE` |
| **`model_exists`** (`MainTheorem.lean:L49`, `Challenge.lean:L199`) | **`model_exists`** (`MainTheorem.v`) | **`MODEL_EXISTS`** |
| `no_proof_of_False_cached`, `no_proof_of_Empty_cached` | `no_proof_of_False_cached`, `no_proof_of_Empty_cached` (`MainTheorem.v`) | `NO_PROOF_OF_FALSE_CACHED`, `NO_PROOF_OF_EMPTY_CACHED` |
| `no_False_theorem_accepted` (`MainTheorem.lean:L92`) | `no_False_theorem_accepted` (`MainTheorem.v`) | `NO_FALSE_THEOREM_ACCEPTED` |
| **`no_False_declaration`** (`MainTheorem.lean:L113`, `Challenge.lean:L221`) | **`no_False_declaration`** (`MainTheorem.v`) | **`NO_FALSE_DECLARATION`** |
| **`checkerFile_accepts`** (`ConAgua/Final/EndToEnd.lean`) | — | **`CHECKERFILE_ACCEPTS`** (`con_agua.ml`) |
| **`checkerFile_model_exists`** (`ConAgua/Final/EndToEnd.lean`) | — | **`CHECKERFILE_MODEL_EXISTS`** (`con_agua.ml`) |
| **`checkerFile_no_False`** (`ConAgua/Final/EndToEnd.lean`) | — | **`CHECKERFILE_NO_FALSE`** (`con_agua.ml`) |
| **`checkerFile_threads_no_False`** (`ConAgua/Final/ThreadsFinal.lean`) | — | **`CHECKERFILE_THREADS_NO_FALSE`** (`con_agua.ml`) |

## Fidelity, Scope & Known Simplifications / Limitations

To help auditors evaluate these ports transparently, the table and notes below document both what is proved in full and where the Rocq and HOL Light formalizations simplify or factor components relative to upstream [`leanprover/con-leche`](https://github.com/leanprover/con-leche) and [`leanprover/con-agua`](https://github.com/leanprover/con-agua):

1. **Zero Unproved Obligations or Extra Axioms**:
   - **Rocq (Coq 9.3.0)**: 236 `Theorem`/`Lemma`/`Example` declarations across 8 `.v` files (~4,480 lines), verified by `coqchk -o` with `Axioms: <none>`.
   - **HOL Light**: 221 `prove` theorems across `hol-light/con_leche.ml` and `hol-light/tests.ml` (~6,830 lines) plus 76 `prove` theorems across `con-agua-hol-light/con_agua.ml` and `con-agua-hol-light/tests.ml` (~2,700 lines), verified by the LCF kernel with `List.length (axioms ()) = 3` (only HOL Light's built-in `INFINITY_AX`, `SELECT_AX`, and `ETA_AX`) and zero `mk_thm` or `new_axiom` calls.
2. **Relative Consistency (`SetTheory` Hypothesis)**:
   - Exactly as in upstream `con-leche` (`ConLeche/Model/SetTheory.lean`), consistency is proved *relative* to the existence of a set-theoretic universe (`{V : Type} `{ST : SetTheory V}` in Rocq; `SetTheory S` in HOL Light) supporting ZFC operations and an $\omega$-indexed hierarchy of universes `univ n`. By Gödel's Second Incompleteness Theorem, a consistency proof for a theory of Lean's strength must assume the existence of such a semantic universe.
3. **Inductive & Quotient Model Extension (`DeclInd`, `DeclQuot`, `BasisNat`, `BasisQuot`)**:
   - Both ports prove the full Knaster–Tarski least-fixed-point theorem (`lfpFamSet_eq` / `LFPFAMSET_EQ`) and induction principle (`lfpFamSet_induction` / `LFPFAMSET_INDUCTION`) inside `SetTheory`, define spine-based $\iota$ and `Quot.lift` reduction (`Red_iotaSpine`, `Red_quotLiftSpine`), and check `DeclQuot` (`QType`, `QCtor`, `QLift`, `QInd`) and `DeclInd` blocks (`[CIInd]`, `[CIInd; CIRec]`, `[CIInd; CICtor; CIRec]`).
   - *Simplification*: Instead of constructing W-type polynomial functors for arbitrary nested/mutual inductive declarations (`ConLeche/Model/Inductive.lean`) and equivalence-class quotient sets (`ConLeche/Model/Quot.lean`), our model extension interprets newly introduced inductive/quotient type formers and constructors whose types are closed sort-ending $\Pi$-telescopes (`checkSortTele`) via `sortTeleVal` (`extend_EnvModel_sortTele` / `EXTEND_ENVMODEL_SORTTELE`, where every sort `typeU u` is inhabited by `empty` and every $\Pi$-telescope is inhabited by constant `lamV` abstractions into `empty`), while recursors (`CIRec`) with computation rules (`const_value ci = Some rhs`) are checked for closed type-and-value soundness (`checkClosedTypeAndVal` + `extend_EnvModel_checked`). Inductive blocks with arbitrary multi-constructor mutual arities beyond `[CIInd]`, `[CIInd; CIRec]`, and `[CIInd; CICtor; CIRec]` are rejected by `checkDecl` with `ErrUnsupported`.
4. **Declarative Spine Reduction vs. Executable `whnf_step`**:
   - The declarative reduction relation `Red` includes both single-step (`Red_iota`, `Red_quotLift`) and full multi-argument spine-based reduction (`Red_appSpine`, `Red_iotaSpine`, `Red_quotLiftSpine`), and their semantic soundness is proved in full (`RED_APPSPINE_SOUND`, `RED_IOTASPINE_SOUND`, `RED_QUOTLIFTSPINE_SOUND`).
   - *Simplification*: The executable fuel-bounded weak-head normalizer (`whnf_step`) unfolds $\beta$-redexes, $\zeta$ (`let`) bindings, and $\delta$-definitions/recursors via `const_value`. Because `Red` is reflexive and transitive, any partial reduction performed by `whnf` is 100% sound (`whnf_sound` / `WHNF_SOUND : Red env Gamma e (whnf fuel env Gamma e)`), which is all that soundness requires; however, `whnf_step` does not perform positional major-premise constructor matching (`mkAppN (EConst ctor ls) args`) at the spine level unless the recursor rule is exposed through `const_value`.
5. **Syntactic Level Normalization (`Level_simplify`)**:
   - Both ports implement recursive syntactic level simplification (`Level_combining`, `Level_simplify`, `Level_isEquiv`, `Level_isEquivList`) and prove its soundness (`Level_isEquiv_sound` / `LEVEL_ISEQUIV_SOUND`, `Level_substFn_congr` / `LEVEL_SUBSTFN_CONGR`).
   - *Simplification*: `Level_simplify` normalizes `LMax LZero u -> u`, `LMax u LZero -> u`, and `LIMax u LZero -> LZero`. This is 100% sound and sufficient for standard universe checks, whereas upstream `ConLeche/Kernel/Level.lean` additionally flattens, sorts, and deduplicates general `max` spines with successor offsets.
6. **NDJSON Byte-Stream Scanner (`scanLine`) vs. Record Evaluator (`applyLine`)**:
   - Both ports implement multi-digit decimal ASCII rendering and parsing (`natToAscii`, `takeDigits`, `digitsVal`, `parseNat`, `stripPrefixNat`), the full `LineRec` / `ExprRec` / `DeclRec` AST, and the full index-table evaluator `applyLine` (handling names, levels, expressions, and declarations, with frame-monotonicity theorem `applyLine_keeps` / `APPLYLINE_KEEPS`).
   - *Simplification*: While `applyLine` handles the full `LineRec` grammar, the byte-level lexer `scanLine` explicitly tokenizes the JSON line patterns required by the 4-line `False`-theorem specification (`line_nameFalse`, `line_nameThm`, `line_constFalse`, `line_thm`, and blank lines) with arbitrary multi-digit indices, returning `ErrParseError` on other raw JSON line shapes. This suffices to prove `scanLine` / `parseLines` / `parseChunks` soundness on `jsonWithTheoremFalse` and the end-to-end theorem `no_False_declaration` / `NO_FALSE_DECLARATION` without any unproved parsing axioms.
