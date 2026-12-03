(* CoreC.proofIrrelI evaluates both sides after a decided left comparison,
   including when that comparison is false. Every infer-only/whnf and
   persistent level-cache effect is retained. *)
open Con_leche;;
open Level_compare;;
open Source_inference;;
open Source_proof_irrel;;
open Source_frame;;
open Source_cached_calls;;
open Source_cached_memo_lanes;;
open Source_cached_effect_simulation;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_level_operation;;
open Source_cached_comparison_lists;;
open Source_fuel_run_composition;;
let SOURCE_CACHED_COMPARE_LEVEL = new_definition
 `source_cachedCompareLevel u v=source_cachedBind(source_cachedEquivM u v)
   (source_cachedLiftFueled SourceUniverseMismatch)`;;
let SOURCE_CACHED_PROOF_TYPE = new_definition
 `source_cachedProofType r d e=source_cachedBind(source_cachedCallIO r d e)(\ty.
   source_cachedBind(source_cachedCallIO r d ty)(source_cachedCallWhnf r d))`;;
let SOURCE_ORIGINAL_PROOF_TYPE = new_definition
 `source_originalProofType r env d e=source_bind(source_call_inferio r env d e)(\ty.
   source_bind(source_call_inferio r env d ty)(source_call_whnf r env d))`;;
let SOURCE_CACHED_PROOF_IRREL_RIGHT = new_definition
 `source_cachedProofIrrelRight r d b left=source_cachedBind(source_cachedProofType r d b)(\sb.
   match sb with ESort v->source_cachedBind(source_cachedCompareLevel v LZero)
    (\right.source_cachedPure(left /\ right)) | _->source_cachedPure F)`;;
let SOURCE_CACHED_PROOF_IRREL = new_definition
 `source_cachedProofIrrel r d a b=source_cachedBind(source_cachedProofType r d a)(\sa.
   match sa with ESort u->source_cachedBind(source_cachedCompareLevel u LZero)
    (source_cachedProofIrrelRight r d b) | _->source_cachedPure F)`;;
let SOURCE_ORIGINAL_BIND_ASSOC = prove
 (`!p:source_error+A. !f:A->source_error+B. !g:B->source_error+C.
   source_bind(source_bind p f)g=source_bind p(\a.source_bind(f a)g)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `p:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND_INR;SOURCE_BIND_INL]);;
let SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE = prove
 (`(!r env d b left.source_proofIrrelRight r env d b left=
   source_bind(source_originalProofType r env d b)(\sb.match sb with ESort v->
    source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv v LZero))
     (\right.INR(left /\ right)) | _->INR F)) /\
  (!r env d a b.source_proofIrrel r env d a b=
   source_bind(source_originalProofType r env d a)(\sa.match sa with ESort u->
    source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv u LZero))
     (source_proofIrrelRight r env d b) | _->INR F))`,
  REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE;SOURCE_ORIGINAL_BIND_ASSOC;
   SOURCE_PROOF_IRREL_RIGHT;SOURCE_PROOF_IRREL_SPLIT]);;
let SOURCE_CACHED_IO_RUN_LOCAL = prove
 (`!mode env r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedCallIO r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SourceMemoIO`;`d:num`;`e:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_RESULT_SIM] THEN
  ASM_MESON_TAC[]);;
let SOURCE_KNOT_PROOF_CALLS_MONOTONE = prove
 (`(!mode env d e.source_fuelMonotone(\fuel.source_call_inferio(source_pureKnot mode fuel)env d e)) /\
   (!mode env d e.source_fuelMonotone(\fuel.source_call_whnf(source_pureKnot mode fuel)env d e))`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MP_TAC(SPECL[`SourceMemoIO`;`mode:source_mode`;`env:kenv`;`d:num`;`e:kexpr`]
     SOURCE_KNOT_UNARY_FAMILY_MONOTONE);
    MP_TAC(SPECL[`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;`d:num`;`e:kexpr`]
     SOURCE_KNOT_UNARY_FAMILY_MONOTONE)] THEN
  REWRITE_TAC[SOURCE_CACHED_UNARY_PURE]);;
let SOURCE_KNOT_PROOF_TYPE_MONOTONE = prove
 (`!mode env d e.source_fuelMonotone
   (\fuel.source_originalProofType(source_pureKnot mode fuel)env d e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE]);;
let SOURCE_KNOT_PROOF_TYPE_RUN = prove
 (`!mode env d e value.
   source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d e)value <=>
   ?ty tty.source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d e)ty /\
    source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d ty)tty /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_TYPE] THEN
  SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;SOURCE_FUEL_MONOTONE_BIND] THEN
  MESON_TAC[]);;
let SOURCE_CACHED_PROOF_TYPE_SIMULATION = prove
 (`!mode env r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedProofType r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_TYPE;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty first tty second.
   source_cachedCallIO r d e st=INR(ty,first) /\ source_cachedCallIO r d ty first=INR(tty,second) /\
   source_cachedCallWhnf r d tty second=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `first:source_cached_state`
    (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_frame d ty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d e)ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d tty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d ty)tty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_KNOT_PROOF_TYPE_RUN]);;
let SOURCE_CACHED_COMPARE_LEVEL_SIMULATION = prove
 (`!mode env u v st value next.source_cachedOK mode env st /\
   source_cachedCompareLevel u v st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_liftFueled SourceUniverseMismatch(uc_equiv u v)=INR value`,
  REWRITE_TAC[SOURCE_CACHED_COMPARE_LEVEL;SOURCE_CACHED_BIND_RUN] THEN
  MESON_TAC[SOURCE_CACHED_EQUIV_M_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN]);;
let SOURCE_KNOT_PROOF_IRREL_RIGHT_MONOTONE = prove
 (`!mode env d b left.source_fuelMonotone
   (\fuel.source_proofIrrelRight(source_pureKnot mode fuel)env d b left)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_TYPE_MONOTONE] THEN
  GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE]);;
let SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION = prove
 (`!mode env r d b left st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d b /\ source_cachedProofIrrelRight r d b left st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_proofIrrelRight(source_pureKnot mode fuel)env d b left)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_IRREL_RIGHT;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?sb interim.source_cachedProofType r d b st=INR(sb,interim) /\
   (match sb with ESort v->source_cachedBind(source_cachedCompareLevel v LZero)
    (\right.source_cachedPure(left /\ right))interim | _->source_cachedPure F interim)=INR(value,next)`
   (X_CHOOSE_THEN `sb:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\
   source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d b)sb`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROOF_TYPE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (match sb with ESort v->source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv v LZero))
     (\right.INR(left /\ right)) | _->INR F)=INR value` STRIP_ASSUME_TAC THENL
   [STRUCT_CASES_TAC(ISPEC `sb:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_COMPARE_LEVEL_SIMULATION;SOURCE_BIND_INR];ALL_TAC] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d b)sb` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR]);;
let SOURCE_CACHED_PROOF_IRREL_SIMULATION = prove
 (`!mode env r d a b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedProofIrrel r d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_proofIrrel(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PROOF_IRREL;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?sa interim.source_cachedProofType r d a st=INR(sa,interim) /\
   (match sa with ESort u->source_cachedBind(source_cachedCompareLevel u LZero)
    (source_cachedProofIrrelRight r d b)interim | _->source_cachedPure F interim)=INR(value,next)`
   (X_CHOOSE_THEN `sa:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\
   source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d a)sa`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROOF_TYPE_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `?u.sa=ESort u` THENL
   [UNDISCH_TAC `?u.sa=ESort u` THEN DISCH_THEN(X_CHOOSE_THEN `u:klevel` SUBST_ALL_TAC);
    SUBGOAL_THEN `value=F /\ next=interim` STRIP_ASSUME_TAC THENL
     [STRUCT_CASES_TAC(ISPEC `sa:kexpr`(cases "kexpr")) THEN
      RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_fuelRuns(\fuel.source_originalProofType(source_pureKnot mode fuel)env d a)sa` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR] THEN
    STRUCT_CASES_TAC(ISPEC `sa:kexpr`(cases "kexpr")) THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?left afterLevel.source_cachedCompareLevel u LZero interim=INR(left,afterLevel) /\
   source_cachedProofIrrelRight r d b left afterLevel=INR(value,next)`
   (X_CHOOSE_THEN `left:bool`(X_CHOOSE_THEN `afterLevel:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterLevel /\
   source_liftFueled SourceUniverseMismatch(uc_equiv u LZero)=INR left` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_COMPARE_LEVEL_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_proofIrrelRight(source_pureKnot mode fuel)env d b left)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_originalProofType(source_pureKnot mode fuel)env d a`;
   `\fuel.source_proofIrrelRight(source_pureKnot mode fuel)env d b left`;`ESort u`;`value:bool`]
   SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_PROOF_TYPE_MONOTONE;SOURCE_KNOT_PROOF_IRREL_RIGHT_MONOTONE] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  MESON_TAC[SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;SOURCE_BIND_INR]);;
let source_cached_proof_irrelevance_theorems=[
 "SOURCE_ORIGINAL_BIND_ASSOC",SOURCE_ORIGINAL_BIND_ASSOC;
 "SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE",SOURCE_ORIGINAL_PROOF_IRREL_DECOMPOSE;
 "SOURCE_CACHED_IO_RUN_LOCAL",SOURCE_CACHED_IO_RUN_LOCAL;
 "SOURCE_KNOT_PROOF_CALLS_MONOTONE",SOURCE_KNOT_PROOF_CALLS_MONOTONE;
 "SOURCE_KNOT_PROOF_TYPE_MONOTONE",SOURCE_KNOT_PROOF_TYPE_MONOTONE;
 "SOURCE_KNOT_PROOF_TYPE_RUN",SOURCE_KNOT_PROOF_TYPE_RUN;
 "SOURCE_CACHED_PROOF_TYPE_SIMULATION",SOURCE_CACHED_PROOF_TYPE_SIMULATION;
 "SOURCE_CACHED_COMPARE_LEVEL_SIMULATION",SOURCE_CACHED_COMPARE_LEVEL_SIMULATION;
 "SOURCE_KNOT_PROOF_IRREL_RIGHT_MONOTONE",SOURCE_KNOT_PROOF_IRREL_RIGHT_MONOTONE;
 "SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION",SOURCE_CACHED_PROOF_IRREL_RIGHT_SIMULATION;
 "SOURCE_CACHED_PROOF_IRREL_SIMULATION",SOURCE_CACHED_PROOF_IRREL_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PROOF IRRELEVANCE VERIFIED] %s\n%!" name)source_cached_proof_irrelevance_theorems;;
