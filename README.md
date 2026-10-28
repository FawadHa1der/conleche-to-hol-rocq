# ConLeche Port to Rocq (Coq) and HOL Light

End-to-end mechanized ports of [`leanprover/con-leche`](https://github.com/leanprover/con-leche) — a verified external Lean 4 declaration checker and its set-theoretic consistency proof — to both **Rocq (Coq 9.3.0)** and **HOL Light**.

Both ports formalize the complete `con-leche` architecture with **zero `Admitted` proofs and zero extra axioms**:

1. **Set Theory Interface & Two-Regime Function Spaces**:
   - Abstract `SetTheory` axiomatization with ZFC operations (`mem`, `empty`, `Empty_mem`, `pair`, `fst_pair`, `snd_pair`, `pt`, `univ`, `univ_trans`, `univ_in_succ`, `empty_in_univ`, `pt_in_univ`, `pair_in_univ`, `piSet`, `mem_piSet`, `piSet_in_univ`, `lamSet`, `app`, `beta_lamSet`, `lamSet_in_piSet`, `ext_lamSet`, `propSub`, `propSub_empty`, `propSub_pt`, `propSub_in_univ0`).
   - Lean universe hierarchy (`typeU 0 = propSub`, `typeU (n + 1) = univ n`), proof-irrelevant propositions (`isProp`, `IsTy`, `eqv`), and two-regime dependent products and lambda abstractions (`piR`, `lamR`, `piV`, `lamV`, `field`, `beta_lamV`, `lamV_in_piV`).
2. **Kernel Syntax & De Bruijn Calculus**:
   - Kernel names (`Name`), universe levels (`Level`, `Level.eval`, `Level.subst`, `Level.isEquiv`), literals (`Literal`, `natLitToConstructor`, `strLitToConstructor`), expressions (`Expr`), de Bruijn lifting and instantiation (`liftN`, `inst0`, `instL`, `vpush`, `shiftE`), declarations (`ConstantVal`, `ConstantInfo`, `BasisKind`, `Declaration`), and kernel environments (`Env`, `Env.find`, `Env.findProj`).
3. **Denotational Semantics & Recursive Evaluator**:
   - Inductive term denotation relation `Denotes` (`ConLeche/Model/Denotes.lean`) and its determinism theorem (`Denotes_functional` / `DENOTES_FUNCTIONAL`).
   - Environment model predicate `Model` (`ConLeche/Model/Denotes.lean`).
   - Total recursive evaluator `interp`, domain predicate `WellDenoted`, context satisfaction `Sat`, and the inductive declaration invariant `EnvModel` with bridge theorem `Model_of_EnvModel` (`MODEL_OF_ENVMODEL`).
4. **Relational & Executable Kernel Typechecker**:
   - Relational judgments `Red`, `DefEq`, `DefEqIn`, `Infer` and their soundness theorems (`Red_sound`, `DefEq_sound`, `DefEqIn_sound`, `Infer_sound`, `kernel_sound`).
   - Single-step and pure fold declaration checkers (`checkDecl`, `checkDeclsPure`, `checkDeclsPure_sound`).
   - Two-phase cached declaration checker (`PendingCheck`, `installDeclStep`, `installAll`, `InstallRun`, `InstalledEnv`, `checkPending`, `checkPendingList`, `GroupChecked`, `FullyChecked`, `checkDecls`), equivalence with the pure fold (`checkDecls_iff_FullyChecked`, `checkDecls_implies_checkDeclsPure`), and soundness (`checkDecls_sound`).
5. **Frontend Pipeline & Main Consistency Theorems**:
   - Prelude and chunk preparation (`builtinPreludeE`, `parseChunks`, `preparePrelude`, `jsonWithTheoremFalse`, `runPipeline`).
   - **Main Result 1 (`model_exists` / `MODEL_EXISTS`)**: If a `SetTheory` exists and `checkDecls` accepts a declaration stream in `verified` mode, the resulting environment has a set-theoretic `Model`.
   - **Main Result 2 (`no_False_declaration` / `NO_FALSE_DECLARATION`)**: Under `SetTheory`, any input chunk stream declaring a theorem of `False` (`jsonWithTheoremFalse chunks`) is guaranteed to be rejected with `inr`/`INL` error by the full pipeline (`preparePrelude` + `checkDecls`).
   - Additional consistency corollaries: `no_constant_of_False`, `no_constant_of_Empty`, `no_proof_of_False_pure`, `no_proof_of_Empty_pure`, `no_proof_of_False_cached`, `no_proof_of_Empty_cached`, and `no_False_theorem_accepted`.

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`rocq/_CoqProject`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/_CoqProject) | Rocq/Coq project configuration (`-R . ConLeche`) |
| [`rocq/SetTheory.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/SetTheory.v) | Set-theoretic universe `SetTheory`, `typeU`, `IsTy`, `eqv`, `piR`/`lamR`, `piV`/`lamV`, beta/typing laws |
| [`rocq/Syntax.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Syntax.v) | Kernel syntax (`Name`, `Level`, `Literal`, `Expr`), de Bruijn operations, `Declaration`, `Env` |
| [`rocq/Denotes.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Denotes.v) | Relational denotation `Denotes`, determinism `Denotes_functional`, and `Model` |
| [`rocq/Semantics.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Semantics.v) | Recursive evaluator `interp`, `WellDenoted`, `Sat`, `EnvModel`, and `Model_of_EnvModel` |
| [`rocq/Kernel.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Kernel.v) | Relational judgments (`Red`, `DefEq`, `DefEqIn`, `Infer`), soundness (`kernel_sound`), executable checkers (`whnf`, `inferType`, `isDefEq`, `checkDecl`, `checkDeclsPure`) |
| [`rocq/Frontend.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/Frontend.v) | Two-phase checker (`InstallRun`, `InstalledEnv`, `GroupChecked`, `FullyChecked`, `checkDecls`) and frontend pipeline (`builtinPreludeE`, `parseChunks`, `preparePrelude`) |
| [`rocq/MainTheorem.v`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/MainTheorem.v) | Environment extension lemmas, `checkDecls_sound`, `model_exists`, `no_False_theorem_accepted`, `no_False_declaration`, and `Print Assumptions` audit |
| [`rocq/verify.sh`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/rocq/verify.sh) | One-command build and standalone `coqchk` verifier for the Rocq port |
| [`hol-light/con_leche.ml`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/hol-light/con_leche.ml) | Complete self-contained HOL Light port and mechanized consistency proofs (55 LCF kernel-verified theorems) |
| [`hol-light/verify.sh`](file:///Users/fawadhaider/code/con-leche-to-rocq-hol/hol-light/verify.sh) | One-command compiler and runner for the HOL Light port with axiom audit |

## Theorem Correspondence Across Lean 4, Rocq 9.3.0, and HOL Light

| Lean 4 (`leanprover/con-leche`) | Rocq 9.3.0 (`rocq/*.v`) | HOL Light (`hol-light/con_leche.ml`) |
| :--- | :--- | :--- |
| `SetTheory` (`Model/SetTheory.lean`) | `SetTheory` (`SetTheory.v`) | `SET_THEORY` (`SetTheory S`) |
| `beta_lamV`, `lamV_in_piV` (`Model/SetTheory.lean`) | `beta_lamV`, `lamV_in_piV` (`SetTheory.v`) | `ST_BETA_LAMV`, `ST_LAMV_IN_PIV` |
| `Denotes`, `Denotes.functional` (`Model/Denotes.lean`) | `Denotes`, `Denotes_functional` (`Denotes.v`) | `DENOTES_RULES`, `DENOTES_FUNCTIONAL` |
| `Model` (`Model/Denotes.lean`) | `Model` (`Denotes.v`) | `MODEL_PRED`, `MODEL_DEF` |
| `interp`, `WellDenoted` (`Model/Interp.lean`) | `interp`, `WellDenoted` (`Semantics.v`) | `interp`, `WELLDENOTED` |
| `Denotes_of_WellDenoted` (`Model/Denotes.lean`) | `Denotes_of_WellDenoted` (`Semantics.v`) | `DENOTES_OF_WELLDENOTED` |
| `EnvModel`, `Model_of_EnvModel` (`Model/Soundness.lean`) | `EnvModel`, `Model_of_EnvModel` (`Semantics.v`) | `ENVMODEL_DEF`, `MODEL_OF_ENVMODEL` |
| `Red_sound`, `DefEq_sound`, `DefEqIn_sound`, `Infer_sound` | `Red_sound`, `DefEq_sound`, `DefEqIn_sound`, `Infer_sound`, `kernel_sound` (`Kernel.v`) | `RED_SOUND`, `DEFEQ_SOUND`, `DEFEQIN_SOUND`, `INFER_SOUND` |
| `checkDeclsPure_sound` (`Verify/StreamThm.lean`) | `checkDeclsPure_sound` (`MainTheorem.v`) | `CHECKDECLSPURE_SOUND` |
| `checkDecls_iff_FullyChecked` (`Verify/Cached/StreamThm.lean`) | `checkDecls_iff_FullyChecked` (`Frontend.v`) | `CHECKDECLS_FULLYCHECKED` |
| `checkDecls_implies_checkDeclsPure` (`Verify/Cached/StreamThm.lean`) | `checkDecls_implies_checkDeclsPure` (`Frontend.v`) | `CHECKDECLS_IMPLIES_CHECKDECLSPURE` |
| `checkDecls_sound` (`Verify/Cached/StreamThm.lean`) | `checkDecls_sound` (`MainTheorem.v`) | `CHECKDECLS_SOUND` |
| **`model_exists`** (`MainTheorem.lean:L49`, `Challenge.lean:L199`) | **`model_exists`** (`MainTheorem.v`) | **`MODEL_EXISTS`** |
| `no_proof_of_False_cached`, `no_proof_of_Empty_cached` | `no_proof_of_False_cached`, `no_proof_of_Empty_cached` (`MainTheorem.v`) | `NO_PROOF_OF_FALSE_CACHED`, `NO_PROOF_OF_EMPTY_CACHED` |
| `no_False_theorem_accepted` (`MainTheorem.lean:L92`) | `no_False_theorem_accepted` (`MainTheorem.v`) | `NO_FALSE_THEOREM_ACCEPTED` |
| **`no_False_declaration`** (`MainTheorem.lean:L113`, `Challenge.lean:L221`) | **`no_False_declaration`** (`MainTheorem.v`) | **`NO_FALSE_DECLARATION`** |

## Running Verification

### 1. Rocq (Coq 9.3.0)
```bash
./rocq/verify.sh
```
This compiles all 7 modules in dependency order (`SetTheory.v`, `Syntax.v`, `Denotes.v`, `Semantics.v`, `Kernel.v`, `Frontend.v`, `MainTheorem.v`), prints the assumption audit (`Closed under the global context`), and runs `coqchk -o -R . ConLeche ConLeche.MainTheorem` to independently verify all proofs with zero extra axioms.

### 2. HOL Light
```bash
./hol-light/verify.sh
```
This compiles and runs `hol-light/con_leche.ml` against the HOL Light LCF kernel, proving all 55 theorems via `prove` and asserting that `axioms ()` contains only the 3 standard HOL Light axioms (`INFINITY_AX`, `SELECT_AX`, `ETA_AX`).
