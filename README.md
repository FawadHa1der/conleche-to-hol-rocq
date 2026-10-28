# ConLeche Port to Rocq (Coq) and HOL Light

End-to-end mechanized ports of [`leanprover/con-leche`](https://github.com/leanprover/con-leche) — a verified external Lean 4 declaration checker and its set-theoretic consistency proof — to both **Rocq (Coq 9.3.0)** and **HOL Light**.

Both ports formalize the complete `con-leche` architecture with **zero `Admitted` proofs, zero semantic shortcuts, and zero extra axioms**:

1. **Set Theory Interface, Two-Regime Function Spaces & Knaster–Tarski Fixed Points (`LfpSet`)**:
   - Abstract `SetTheory` axiomatization with ZFC operations (`mem`, `pt`, `univ`, `sep`, `upair`, `sUnion`, `pow`, `piSet`, `graph`, `app`, `field`), `Sub`, `bUnion`, `iteV`, `unitSet`, `truthVal`, `empty`, and `eqv`.
   - Lean universe hierarchy (`typeU 0 = univ 0`, `typeU (n + 1)`), `Strict1`, `IsTy`, and two-regime dependent products and lambda abstractions (`piR`, `lamR`, `piV`, `lamV`, `app_lamV`, `lamV_mem`, `piV_mem_typeU`).
   - Knaster–Tarski least fixed points for inductive families (`InUniv`, `FamLe`, `IsClosedFam`, `MonoFam`, `MapsFam`, `lfpFamSet`, `lfpFamSet_eq` / `LFPFAMSET_EQ`, `sepFam`, `lfpFamSet_induction` / `LFPFAMSET_INDUCTION`, `closedFam_zero` / `CLOSEDFAM_ZERO`).
2. **Kernel Syntax & De Bruijn Calculus**:
   - Kernel names (`Name` / `kname`), universe levels (`Level` / `klevel`, `Level_eval`, `Level_subst`, `Level_substFn`, `Level_isEquiv`, `Level_isEquivList`), literals (`Literal` / `kliteral`, `natLitToConstructor`, `charListToConstructor`, `strLitToConstructor`), expressions (`Expr` / `kexpr`), de Bruijn lifting and instantiation (`liftN`, `inst`, `inst0`, `instL`, `usesVar`, `looseBVarsBounded`), declarations (`ConstantVal`, `ConstantInfo`, `RecRule`, `QuotKind`, `BasisKind`, `Declaration`, `NatOpPinSet`), and kernel environments (`Env` / `kenv`, `Env_find`, `Env_findProj`).
3. **Denotational Semantics & Recursive Evaluator**:
   - Inductive term denotation relation `Denotes` (`ConLeche/Model/Denotes.lean`) and its determinism theorem (`Denotes_functional` / `DENOTES_FUNCTIONAL`).
   - Environment model predicate `Model` (`ConLeche/Model/Denotes.lean`).
   - Total recursive evaluator `interp`, domain predicate `WellDenoted` (including `natLit_wf` and `strLit_wf`), context satisfaction `Sat`, frame preservation across environment extension (`interp_WellDenoted_extend` / `INTERP_WELLDENOTED_EXTEND`), and the inductive declaration invariant `EnvModel` with bridge theorem `Model_of_EnvModel` (`MODEL_OF_ENVMODEL`).
4. **Pure Syntactic 32-Rule Kernel Judgments & Executable Fuel-Bounded Checker**:
   - Mutual inductive syntactic typing and reduction judgments (`Red`, `DefEq`, `DefEqIn`, `Infer`) covering $\beta$, $\zeta$, $\delta$, $\iota$ (`Red_iota`), `Quot.lift` (`Red_quotLift`), `Nat`/`String` literal reduction (`Red_natLit`, `Red_strLit`), proof irrelevance (`DefEq_proofIrrel`), $\eta$-expansion (`DefEq_eta`, `DefEqIn_eta`), and their soundness theorems (`kernel_sound` / `KERNEL_SOUND`, `red_sound` / `RED_SOUND`, `defeq_sound` / `DEFEQ_SOUND`, `defeqIn_sound` / `DEFEQIN_SOUND`, `infer_sound` / `INFER_SOUND`).
   - Executable fuel-bounded `whnf`, `inferType`, `isDefEq`, and `checkClosedTypeAndVal` with soundness theorems (`whnf_sound` / `WHNF_SOUND`, `inferType_sound` / `INFERTYPE_SOUND`, `isDefEq_sound` / `ISDEFEQ_SOUND`, `checkClosedTypeAndVal_sound` / `CHECKCLOSEDTYPEANDVAL_SOUND`).
   - Constructive `EnvModel` extension theorems (`extend_EnvModel_general` / `EXTEND_ENVMODEL_GENERAL`, `extend_EnvModel_checked` / `EXTEND_ENVMODEL_CHECKED`, `extend_EnvModel_sortType` / `EXTEND_ENVMODEL_SORTTYPE`, `eqCI_model_props` / `EQCI_MODEL_PROPS`, `eqVal_Beta` / `EQVAL_BETA`).
   - Pure syntactic declaration checker (`checkDecl`, `checkDeclsPure`) supporting `BasisFalse`, `BasisEmpty`, `BasisEq`, `BasisNat`, `BasisQuot`, `DeclDefn`, `DeclThm`, `DeclOpaque`, `DeclQuot` (`QType`, `QCtor`, `QLift`, `QInd`), `DeclInd` (`CIInd` and `[CIInd; CIRec]`), and `NatOpPinSet` (`pin_div`, `pin_mod`), plus two-phase cached declaration checking (`InstallRun`, `InstalledEnv`, `GroupChecked`, `FullyChecked`, `checkDecls`, `checkDecls_FullyChecked` / `CHECKDECLS_FULLYCHECKED`, `checkDecls_implies_checkDeclsPure` / `CHECKDECLS_IMPLIES_CHECKDECLSPURE`, `checkDecls_sound` / `CHECKDECLS_SOUND`).
5. **Direct-to-`Expr` NDJSON Export Parser & Main Consistency Theorems**:
   - Byte-level 4-line `lean4export` JSON/index-table parser (`stripPrefix`, `scanLine`, `table_get`, `table_bound`, `StateD`, `applyLine`, `Keeps`, `parseLines`, `concatBytes`, `splitLines`, `joinLines`, `parseChunks`, `preparePrelude`) and `jsonWithTheoremFalse` byte template (`ConLeche/Accepts.lean` and `ConLeche/Verify/Frontend/FileFalse.lean`), with template soundness (`parseLines_template` / `PARSELINES_TEMPLATE`, `parseChunks_jsonWithTheoremFalse` / `PARSECHUNKS_JSONWITHTHEOREMFALSE`).
   - **Main Result 1 (`model_exists` / `MODEL_EXISTS`)**: If a `SetTheory` exists and `checkDecls` accepts a declaration stream in `ModeVerified`, the resulting environment has a set-theoretic `Model`.
   - **Main Result 2 (`no_False_declaration` / `NO_FALSE_DECLARATION`)**: Under `SetTheory`, any input byte-chunk stream matching the 4-line `lean4export` JSON template declaring a theorem of `False` (`jsonWithTheoremFalse chunks`) is guaranteed to be rejected with an error (`inl`/`INL`) by `runPipeline`.

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`rocq/_CoqProject`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/_CoqProject) | Rocq/Coq project configuration (`-R . ConLeche`) |
| [`rocq/SetTheory.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/SetTheory.v) | Set-theoretic universe `SetTheory`, `typeU`, `IsTy`, `eqv`, `piV`/`lamV`, and Knaster–Tarski `lfpFamSet` |
| [`rocq/Syntax.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Syntax.v) | Kernel syntax (`Name`, `Level`, `Literal`, `Expr`), de Bruijn operations, `QuotKind`, `RecRule`, `Declaration`, `Env` |
| [`rocq/Denotes.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Denotes.v) | Relational denotation `Denotes`, determinism `Denotes_functional`, and `Model` |
| [`rocq/Semantics.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Semantics.v) | Recursive evaluator `interp`, `WellDenoted`, de Bruijn/level substitution & environment extension lemmas, `Sat`, `EnvModel`, and `Model_of_EnvModel` |
| [`rocq/Kernel.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Kernel.v) | Pure syntactic 32-rule mutual inductive `Red`/`DefEq`/`DefEqIn`/`Infer` and semantic soundness (`kernel_sound`) |
| [`rocq/Frontend.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Frontend.v) | Executable `whnf`/`inferType`/`isDefEq`/`checkClosedTypeAndVal`, pure `checkDecl`, two-phase `checkDecls`, and 4-line `lean4export` JSON parser (`scanLine`, `applyLine`, `parseLines`, `parseChunks`, `jsonWithTheoremFalse`) |
| [`rocq/MainTheorem.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/MainTheorem.v) | Constructive `EnvModel` extension theorems, `checkDecls_sound`, `model_exists`, `no_False_theorem_accepted`, `no_False_declaration`, and `Print Assumptions` audit |
| [`rocq/verify.sh`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/verify.sh) | One-command build and standalone `coqchk -o` verifier for the Rocq port |
| [`hol-light/con_leche.ml`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/hol-light/con_leche.ml) | Complete self-contained HOL Light port (5,755 lines, 178 LCF kernel-verified theorems via `prove`) |
| [`hol-light/verify.sh`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/hol-light/verify.sh) | One-command compiler and runner for the HOL Light port with axiom audit (`List.length (axioms ()) = 3`) |

## Theorem Correspondence Across Lean 4, Rocq 9.3.0, and HOL Light

| Lean 4 (`leanprover/con-leche`) | Rocq 9.3.0 (`rocq/*.v`) | HOL Light (`hol-light/con_leche.ml`) |
| :--- | :--- | :--- |
| `SetTheory` (`Model/SetTheory.lean`) | `SetTheory` (`SetTheory.v`) | `SET_THEORY` (`SetTheory S`) |
| `lfpFamSet_eq`, `lfpFamSet_induction` (`Model/LfpSet.lean`) | `lfpFamSet_eq`, `lfpFamSet_induction` (`SetTheory.v`) | `LFPFAMSET_EQ`, `LFPFAMSET_INDUCTION` |
| `Denotes`, `Denotes.functional` (`Model/Denotes.lean`) | `Denotes`, `Denotes_functional` (`Denotes.v`) | `DENOTES_RULES`, `DENOTES_FUNCTIONAL` |
| `Model` (`Model/Denotes.lean`) | `Model` (`Denotes.v`) | `MODEL_PRED`, `MODEL_DEF` |
| `interp`, `WellDenoted` (`Model/Interp.lean`) | `interp`, `WellDenoted` (`Semantics.v`) | `interp`, `WellDenoted` |
| `Denotes_of_WellDenoted` (`Model/Denotes.lean`) | `Denotes_of_WellDenoted` (`Semantics.v`) | `DENOTES_OF_WELLDENOTED` |
| `EnvModel`, `Model_of_EnvModel` (`Model/Soundness.lean`) | `EnvModel`, `Model_of_EnvModel` (`Semantics.v`) | `ENVMODEL_DEF`, `MODEL_OF_ENVMODEL` |
| `Red_sound`, `DefEq_sound`, `DefEqIn_sound`, `Infer_sound` | `red_sound`, `defeq_sound`, `defeqIn_sound`, `infer_sound`, `kernel_sound` (`Kernel.v`) | `RED_SOUND`, `DEFEQ_SOUND`, `DEFEQIN_SOUND`, `INFER_SOUND`, `KERNEL_SOUND` |
| `whnf_sound`, `inferType_sound`, `isDefEq_sound` | `whnf_sound`, `inferType_sound`, `isDefEq_sound` (`Frontend.v`) | `WHNF_SOUND`, `INFERTYPE_SOUND`, `ISDEFEQ_SOUND` |
| `checkDeclsPure_sound` (`Verify/StreamThm.lean`) | `checkDeclsPure_sound` (`MainTheorem.v`) | `CHECKDECLSPURE_SOUND` |
| `checkDecls_iff_FullyChecked` (`Verify/Cached/StreamThm.lean`) | `checkDecls_FullyChecked` (`Frontend.v`) | `CHECKDECLS_FULLYCHECKED` |
| `checkDecls_implies_checkDeclsPure` (`Verify/Cached/StreamThm.lean`) | `checkDecls_implies_checkDeclsPure` (`Frontend.v`) | `CHECKDECLS_IMPLIES_CHECKDECLSPURE` |
| `checkDecls_sound` (`Verify/Cached/StreamThm.lean`) | `checkDecls_sound` (`MainTheorem.v`) | `CHECKDECLS_SOUND` |
| `parseChunks_jsonWithTheoremFalse` (`Verify/Frontend/FileFalse.lean`) | `parseChunks_jsonWithTheoremFalse` (`Frontend.v`) | `PARSECHUNKS_JSONWITHTHEOREMFALSE` |
| **`model_exists`** (`MainTheorem.lean:L49`, `Challenge.lean:L199`) | **`model_exists`** (`MainTheorem.v`) | **`MODEL_EXISTS`** |
| `no_proof_of_False_cached`, `no_proof_of_Empty_cached` | `no_proof_of_False_cached`, `no_proof_of_Empty_cached` (`MainTheorem.v`) | `NO_PROOF_OF_FALSE_CACHED`, `NO_PROOF_OF_EMPTY_CACHED` |
| `no_False_theorem_accepted` (`MainTheorem.lean:L92`) | `no_False_theorem_accepted` (`MainTheorem.v`) | `NO_FALSE_THEOREM_ACCEPTED` |
| **`no_False_declaration`** (`MainTheorem.lean:L113`, `Challenge.lean:L221`) | **`no_False_declaration`** (`MainTheorem.v`) | **`NO_FALSE_DECLARATION`** |

## Running Verification

### 1. Rocq (Coq 9.3.0)
```bash
./rocq/verify.sh
```
This compiles all 7 modules in dependency order (`SetTheory.v`, `Syntax.v`, `Denotes.v`, `Semantics.v`, `Kernel.v`, `Frontend.v`, `MainTheorem.v`), prints the assumption audit (`Closed under the global context`), and runs `coqchk -o -R . ConLeche ConLeche.MainTheorem` to independently verify all proofs with zero extra axioms (`Axioms: <none>`).

### 2. HOL Light
```bash
./hol-light/verify.sh
```
This compiles and runs `hol-light/con_leche.ml` against the HOL Light LCF kernel, proving all 178 theorems via `prove` and asserting that `axioms ()` contains only the 3 standard HOL Light axioms (`INFINITY_AX`, `SELECT_AX`, `ETA_AX`).
